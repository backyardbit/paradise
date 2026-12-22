#!/usr/bin/env python3
"""Tests the compiler itself. Paradise programs don't need these; a compiler that isn't verified yet does."""
import glob, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMPILER = os.path.join(ROOT, "build", "paradise")
bad = 0


def check(*files):
    r = subprocess.run([COMPILER, "check", *files], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def report(ok, name, detail=""):
    global bad
    bad += not ok
    print(("ok    " if ok else "FAIL  ") + name + ("\n" + detail if detail and not ok else ""))


for f in sorted(glob.glob(os.path.join(ROOT, "tests", "reject_*.para"))):
    want = {}
    for i, line in enumerate(open(f), 1):
        if "  #! " in line:
            want[i] = line.split("  #! ")[1].strip()
    code, out = check(f)
    got = {}
    for m in re.finditer(r"^error: (.*)\n  --> .*:(\d+):\d+$", out, re.M):
        got.setdefault(int(m[2]), []).append(m[1])
    problems = [f"  line {i}: expected `{w}`, got {got.get(i, 'nothing')}" for i, w in want.items()
                if not any(w in g for g in got.get(i, []))]
    problems += [f"  line {i}: unexpected {g}" for i, g in got.items() if i not in want]
    if code != 1:
        problems.append(f"  exit status {code}\n{out[-2000:]}")
    report(not problems, f"{os.path.relpath(f, ROOT)} ({len(want)} expected errors)", "\n".join(sorted(problems)))

sources = [os.path.join(ROOT, "compiler", n + ".para") for n in ("lexer", "ast", "parser", "types", "checker", "main")]
for name, files in [("the compiler's own source", sources)] + [(os.path.relpath(f, ROOT), [f]) for f in sorted(glob.glob(os.path.join(ROOT, "examples", "*.para")))]:
    code, out = check(*files)
    report(code == 0, name, out[:3000])

sys.exit(bad > 0)
