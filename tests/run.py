#!/usr/bin/env python3
"""Tests the compiler and the proof checker. Paradise programs don't need these; a compiler that isn't verified yet does."""
import glob, os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
COMPILER = os.path.join(ROOT, "build", "paradise")
bad = 0


def check(*files, program=COMPILER):
    r = subprocess.run([program, "check", *files], capture_output=True, text=True,
                       env=dict(os.environ, ASAN_OPTIONS="detect_leaks=0:exitcode=66"))
    return r.returncode, r.stdout + r.stderr


def report(ok, name, detail=""):
    global bad
    bad += not ok
    print(("ok    " if ok else "FAIL  ") + name + ("\n" + detail if detail and not ok else ""))


def rejects(f, program, label=""):
    """Every line marked `#!` must give an error containing that text, and no other line may give one."""
    want = {}
    for i, line in enumerate(open(f), 1):
        if "  #! " in line:
            want[i] = line.split("  #! ")[1].strip()
    code, out = check(f, program=program)
    got = {}
    for m in re.finditer(r"^error: (.*)\n  --> .*:(\d+):\d+$", out, re.M):
        got.setdefault(int(m[2]), []).append(m[1])
    problems = [f"  line {i}: expected `{w}`, got {got.get(i, 'nothing')}" for i, w in want.items()
                if not any(w in g for g in got.get(i, []))]
    problems += [f"  line {i}: unexpected {g}" for i, g in got.items() if i not in want]
    if code != 1:
        problems.append(f"  exit status {code}\n{out[-2000:]}")
    report(not problems, f"{os.path.relpath(f, ROOT)} ({len(want)} expected errors){label}", "\n".join(sorted(problems)))


for f in sorted(glob.glob(os.path.join(ROOT, "tests", "reject_*.para"))):
    rejects(f, COMPILER)

sources = [os.path.join(ROOT, "compiler", n + ".para") for n in ("lexer", "ast", "parser", "types", "checker", "main")]
kernel = [os.path.join(ROOT, "kernel", n + ".para") for n in ("term", "eval", "show", "check", "inductive", "syntax", "main")]
programs = [("the compiler's own source", sources), ("the proof checker's own source", kernel),
            # The prover will call the proof checker from inside the compiler, so their names must not clash.
            ("the compiler and the proof checker together", sources[:-1] + kernel[:-2])]
for name, files in programs + [(os.path.relpath(f, ROOT), [f]) for f in sorted(glob.glob(os.path.join(ROOT, "examples", "*.para")))]:
    code, out = check(*files)
    report(code == 0, name, out[:3000])

# Programs that say what they print.
STAGE0 = os.path.join(ROOT, "stage0", "target", "release", "stage0")
for f in sorted(glob.glob(os.path.join(ROOT, "examples", "*.para"))):
    want = "".join(l[len("# prints: "):] for l in open(f) if l.startswith("# prints: "))
    if want:
        exe = os.path.join(ROOT, "build", "test_" + os.path.basename(f)[:-5])
        c = subprocess.run([STAGE0, f], capture_output=True, text=True)
        cc = subprocess.run(["clang", "-O1", "-w", "-fsanitize=address,undefined", "-x", "c", "-", "-o", exe], input=c.stdout, capture_output=True, text=True)
        env = dict(os.environ, ASAN_OPTIONS="detect_leaks=0")
        out = subprocess.run([exe], capture_output=True, text=True, env=env).stdout if cc.returncode == 0 else c.stderr + cc.stderr
        report(out == want, "running " + os.path.relpath(f, ROOT), f"  expected {want!r}\n  got      {out!r}")

# The proof checker's tests run twice: as built, and with the sanitizers, because a memory error or an
# overflow inside it could make it accept a false proof.
KERNEL = os.path.join(ROOT, "build", "kernel")
SANITIZED = os.path.join(ROOT, "build", "test_kernel")
c = subprocess.run([STAGE0, *kernel], capture_output=True, text=True)
cc = subprocess.run(["clang", "-O1", "-w", "-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-x", "c", "-", "-o", SANITIZED],
                    input=c.stdout, capture_output=True, text=True)
report(cc.returncode == 0, "building the proof checker with sanitizers", c.stderr + cc.stderr)
for program, label in [(KERNEL, ""), (SANITIZED, ", with sanitizers")]:
    for f in sorted(glob.glob(os.path.join(ROOT, "tests", "reject_*.proof"))):
        rejects(f, program, label)
    for f in sorted(glob.glob(os.path.join(ROOT, "tests", "accept_*.proof"))):
        code, out = check(f, program=program)
        # Only this exact outcome counts. A crash, a timeout or anything else is a failure.
        report(code == 0 and out.startswith("proofs ok: "), os.path.relpath(f, ROOT) + label, out[:3000])

# The second proof checker, tests/oracle.py, must reject the same lines and accept the same files.
# The files named `deep` take it too long.
sys.path.insert(0, os.path.join(ROOT, "tests"))
import oracle
for f in sorted(glob.glob(os.path.join(ROOT, "tests", "*.proof"))):
    if "deep" in f:
        continue
    text = open(f).read()
    try:
        rejected, _ = oracle.check_text(text)
        got = sorted({text.count("\n", 0, pos) + 1 for pos, _ in rejected})
        want = [i for i, line in enumerate(text.split("\n"), 1) if "  #! " in line]
        detail = f"  it rejects lines {got}\n  and these should be rejected: {want}"
    except Exception as e:
        got, want, detail = None, [], f"  it broke: {e!r}"
    report(got == want, "the second proof checker on " + os.path.relpath(f, ROOT), detail)

# Damaged proofs, on which the proof checker must agree with the second checker in tests/oracle.py.
# This is a short run. `python3 tests/fuzz.py --count 100000 --seed N FILE...` is a long one.
corpus = [f for f in sorted(glob.glob(os.path.join(ROOT, "tests", "accept_*.proof"))) if "deep" not in f]
for flags, label in [(["--count", "400"], ""), (["--count", "100", "--sanitized", "--kernel", SANITIZED], ", with sanitizers")]:
    r = subprocess.run([sys.executable, os.path.join(ROOT, "tests", "fuzz.py"), *flags, *corpus], capture_output=True, text=True)
    report(r.returncode == 0, "fuzzing the proof checker" + label, (r.stdout + r.stderr)[-3000:])

sys.exit(bad > 0)
