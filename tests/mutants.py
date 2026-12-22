#!/usr/bin/env python3
"""Tests the proof checker's tests: plants one bug at a time in a copy of kernel/, and reports any bug
that neither the accept and reject files nor the fuzzer notice.

    python3 tests/mutants.py [NUMBER...]

Every bug in BUGS makes the checker wrong, so every one must be caught. Add one here with each rule the
checker gains. It takes a few minutes, so tests/run.py doesn't run it.
"""
import glob, os, re, shutil, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STAGE0 = os.path.join(ROOT, "stage0", "target", "release", "stage0")
FILES = ["term", "eval", "show", "check", "syntax", "main"]

# File, the text to replace, and what to put there. The text must occur exactly once.
BUGS = [
    # Universes
    ("check", "            return Value.Sort(max(from_level, to_level))", "            return Value.Sort(to_level)"),
    ("check", "            if to_level == 0:\n                return Value.Sort(0)\n", ""),
    ("check", "            return Value.Sort(level + 1)", "            return Value.Sort(level)"),
    ("check", "    if theorem and level != 0:", "    if False:"),
    # Typing
    ("check", "                    check_term(k, c, arg, eval(k.decls, env, domain))\n", "                    infer(k, c, arg)\n"),
    ("check", "                    if not conv(k.decls, c.size, d, wd):", "                    if False:"),
    ("check", "    return define(c, name, eval(k.decls, c.env, value), tv)", "    return bind(c, name, tv)"),
    ("check", "    if not conv(k.decls, c.size, got, want):\n        complain", "    if not conv(k.decls, 0, got, want):\n        complain"),
    # Conversion
    ("eval", "                case Var(other, _, _):\n                    return level == other", "                case Var(other, _, _):\n                    return True"),
    ("eval", "                    if not conv(ds, size, d, eval(ds, env2, domain2)):\n                        return False\n                    x = fresh(size, name, d)\n                    return conv(ds, size + 1, eval(ds, Env.Bind(x, env), body), eval(ds, Env.Bind(x, env2), body2))",
     "                    x = fresh(size, name, d)\n                    return conv(ds, size + 1, eval(ds, Env.Bind(x, env), body), eval(ds, Env.Bind(x, env2), body2))"),
    ("eval", "            return conv(ds, size + 1, apply(ds, a, x), apply(ds, b, x))", "            return conv(ds, size, apply(ds, a, x), apply(ds, b, x))"),
    ("eval", "                    x = fresh(size, name, d)\n                    return conv(ds, size + 1, eval(ds, Env.Bind(x, env), body), eval(ds, Env.Bind(x, env2), body2))",
     "                    x = fresh(size, name, d)\n                    return conv(ds, size, eval(ds, Env.Bind(x, env), body), eval(ds, Env.Bind(x, env2), body2))"),
    ("eval", "        case Let(_, _, value, body):\n            return eval(ds, Env.Bind(eval(ds, env, value), env), body)",
     "        case Let(_, _, value, body):\n            return eval(ds, Env.Bind(eval(ds, env, value), Env.Empty), body)"),
    # What counts as a proof
    ("eval", "                case Sort(level):\n                    return level == 0\n", "                case Sort(level):\n                    return level <= 1\n"),
    ("eval", "            x = fresh(size, name, eval(ds, env, domain))\n            return is_proof(ds, size + 1, eval(ds, Env.Bind(x, env), body))", "            return True"),
    ("eval", "            x = fresh(size, name, eval(ds, env, domain))\n            return is_prop(ds, size + 1, eval(ds, Env.Bind(x, env), body))",
     "            return is_prop(ds, size, eval(ds, env, domain))"),
    # Names
    ("syntax", "            return Term.Var(len(p.scope) - 1 - i)", "            return Term.Var(i)"),
    ("syntax", "        p.scope.append(-1)\n", ""),
]


def build(source, out):
    c = subprocess.run([STAGE0] + [os.path.join(source, n + ".para") for n in FILES], capture_output=True, text=True)
    if c.returncode:
        return c.stderr
    cc = subprocess.run(["clang", "-O1", "-w", "-x", "c", "-", "-o", out], input=c.stdout, capture_output=True, text=True)
    return cc.stderr if cc.returncode else None


def suite(kernel):
    """The test files that the kernel gets wrong."""
    wrong = []
    for f in sorted(glob.glob(os.path.join(ROOT, "tests", "accept_*.proof"))):
        if subprocess.run([kernel, "check", f], capture_output=True, text=True, timeout=120).returncode != 0:
            wrong.append(os.path.basename(f))
    for f in sorted(glob.glob(os.path.join(ROOT, "tests", "reject_*.proof"))):
        r = subprocess.run([kernel, "check", f], capture_output=True, text=True, timeout=120)
        want = {i for i, line in enumerate(open(f), 1) if "  #! " in line}
        got = {int(m[1]) for m in re.finditer(r"^  --> .*:(\d+):\d+$", r.stdout, re.M)}
        if want != got:
            wrong.append(f"{os.path.basename(f)} (lines {sorted(want ^ got)[:5]})")
    return wrong


def main():
    chosen = [int(n) for n in sys.argv[1:]] or range(len(BUGS))
    corpus = [f for f in sorted(glob.glob(os.path.join(ROOT, "tests", "accept_*.proof"))) if "deep" not in f]
    missed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for i in chosen:
            name, old, new = BUGS[i]
            source = os.path.join(tmp, "kernel")
            shutil.rmtree(source, ignore_errors=True)
            shutil.copytree(os.path.join(ROOT, "kernel"), source)
            path = os.path.join(source, name + ".para")
            text = open(path).read()
            label = f"bug {i} in {name}.para ({' '.join(new.split())[:50]!r})"
            if text.count(old) != 1:
                print(f"STALE {label}: its text occurs {text.count(old)} times")
                missed += 1
                continue
            open(path, "w").write(text.replace(old, new))
            err = build(source, os.path.join(tmp, "mutant"))
            if err:
                print(f"STALE {label}: it doesn't build\n{err[:500]}")
                missed += 1
                continue
            try:
                wrong = suite(os.path.join(tmp, "mutant"))
            except subprocess.TimeoutExpired:
                wrong = ["a test ran out of time"]
            fuzz = subprocess.run([sys.executable, os.path.join(ROOT, "tests", "fuzz.py"), "--count", "1000",
                                   "--kernel", os.path.join(tmp, "mutant"), *corpus], capture_output=True, text=True)
            by = (["the test files: " + wrong[0]] if wrong else []) + (["the fuzzer"] if fuzz.returncode else [])
            if not wrong:
                missed += 1
            print(f"{'ok    ' if wrong else 'MISS  '}{label}: " + ("caught by " + " and ".join(by) if by else "nothing notices"))
    print(f"{missed} of {len(chosen)} planted bugs get past the test files")
    sys.exit(missed > 0)


if __name__ == "__main__":
    main()
