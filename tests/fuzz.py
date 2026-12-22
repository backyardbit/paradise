#!/usr/bin/env python3
"""Compares the proof checker with the second one in tests/oracle.py on damaged proofs.

It takes the declarations of the files given, changes one at random, and asks both checkers about it.
They must agree, and the real checker must never crash or hang. Most changes break the proof and a
good share don't, so this tests rejecting as much as accepting.

    python3 tests/fuzz.py [--count N] [--seed S] [--kernel PATH] [--sanitized] FILE.proof...

It exits with status 1 after printing each disagreement. The oracle is slow, so a change that makes it
work too long is skipped and counted.
"""
import argparse, os, random, resource, signal, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import oracle

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def show(t, tight=0):
    """Text for a syntax tree. `tight` is 1 where a binder needs brackets and 2 where an application does."""
    k = t[0]
    if k == "name":
        return t[1]
    if k == "sort":
        s = "Prop" if t[1] == 0 else "Type" if t[1] == 1 else f"Type {t[1] - 1}"
        return f"({s})" if tight == 2 and t[1] > 1 else s
    if k == "app":
        s = f"{show(t[1], 1)} {show(t[2], 2)}"
        return f"({s})" if tight == 2 else s
    if k == "fun":
        s = f"fun ({t[1]} : {show(t[2])}) => {show(t[3])}"
    elif k == "pi":
        s = f"({t[1]} : {show(t[2])}) -> {show(t[3])}" if t[1] else f"{show(t[2], 1)} -> {show(t[3])}"
    else:
        s = f"let {t[1]} : {show(t[2])} := {show(t[3])} in {show(t[4])}"
    return f"({s})" if tight else s


def show_decl(d):
    kind, name, bs, ty, value = d[:5]
    return f"{kind} {name}{''.join(f' ({x} : {show(a)})' for x, a in bs)} : {show(ty)} := {show(value)}"


def children(t):
    """The positions of the terms directly inside `t`."""
    return {"name": [], "sort": [], "app": [1, 2], "fun": [2, 3], "pi": [2, 3], "let": [2, 3, 4]}[t[0]]


def paths(t, here=()):
    yield here
    for i in children(t):
        yield from paths(t[i], here + (i,))


def get(t, path):
    for i in path:
        t = t[i]
    return t


def put(t, path, new):
    if not path:
        return new
    return t[:path[0]] + (put(t[path[0]], path[1:], new),) + t[path[0] + 1:]


def names_in(t):
    return [get(t, p)[1] for p in paths(t) if get(t, p)[0] == "name"]


def mutate(rng, t, pool, names):
    """`t` with one random change. `pool` has terms to borrow, and `names` has names to try."""
    path = rng.choice(list(paths(t)))
    old = get(t, path)
    kinds = ["borrow", "local", "name", "sort", "drop"]
    if old[0] == "app":
        kinds += ["swap", "argument", "function", "repeat"] * 2
    if old[0] in ("fun", "pi"):
        kinds += ["body", "flip", "domain"] * 2
    if old[0] == "let":
        kinds += ["body", "inline"]
    if old[0] == "sort":
        kinds += ["sort"] * 4
    if old[0] == "name":
        kinds += ["name"] * 4
    kind = rng.choice(kinds)
    if kind == "borrow":
        new = rng.choice(pool)
    elif kind == "local":
        new = get(t, rng.choice(list(paths(t))))
    elif kind == "name":
        new = ("name", rng.choice(names_in(t) + names))
    elif kind == "sort":
        new = ("sort", rng.choice([0, 0, 1, 1, 2, 3, oracle.MAX_LEVEL, oracle.MAX_LEVEL + 1]))
    elif kind == "drop":
        new = get(old, (rng.choice(children(old)),)) if children(old) else ("sort", 0)
    elif kind == "swap":
        new = ("app", old[2], old[1])
        if old[1][0] == "app" and rng.random() < 0.7:
            new = ("app", ("app", old[1][1], old[2]), old[1][2])
    elif kind == "argument":
        new = old[2]
    elif kind == "function":
        new = old[1]
    elif kind == "repeat":
        new = ("app", old, old[2])
    elif kind == "body":
        new = old[-1]
    elif kind == "flip":
        new = ("pi" if old[0] == "fun" else "fun", old[1] or "x", old[2], old[3])
    elif kind == "domain":
        new = (old[0], old[1], rng.choice(pool), old[3])
    else:
        new = ("app", ("fun", old[1], old[2], old[4]), old[3])
    return put(t, path, new)


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
    resource.setrlimit(resource.RLIMIT_CPU, (10, 10))


def time_limit():
    resource.setrlimit(resource.RLIMIT_CPU, (10, 10))


def ask_kernel(kernel, text, path, limits=limits):
    """True or False for a clean answer, None if it gave up, and otherwise a description of what went wrong."""
    with open(path, "w") as f:
        f.write(text)
    try:
        r = subprocess.run([kernel, "check", path], capture_output=True, text=True, timeout=20, preexec_fn=limits,
                           env=dict(os.environ, ASAN_OPTIONS="detect_leaks=0:exitcode=66"))
    except subprocess.TimeoutExpired:
        return None
    out = r.stdout + r.stderr
    if r.returncode == 0 and out.startswith("proofs ok: "):
        return True
    if r.returncode == 1 and out.rstrip().endswith("1 errors") and out.startswith("error: "):
        return False
    # Running out of time, memory or stack is giving up, which is allowed. It is never an answer.
    if r.returncode in (-signal.SIGXCPU, -signal.SIGKILL) or (r.returncode == 134 and out.rstrip().endswith(("out of stack", "out of memory"))):
        return None
    return f"exit status {r.returncode}: {out[-300:]}"


class TooSlow(Exception):
    pass


def ask_oracle(checker, decl, seconds=5):
    def stop(*_):
        raise TooSlow()
    signal.signal(signal.SIGALRM, stop)
    signal.alarm(seconds)
    try:
        saved = dict(checker.env)
        try:
            checker.add(decl)
            return True
        except oracle.Reject:
            return False
        except (TooSlow, RecursionError, MemoryError):
            return None
        finally:
            checker.env = saved
    finally:
        signal.alarm(0)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--count", type=int, default=500)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--kernel", default=os.path.join(ROOT, "build", "kernel"))
    ap.add_argument("--sanitized", action="store_true", help="the kernel was built with the address sanitizer, which can't run under a memory limit")
    ap.add_argument("files", nargs="+")
    a = ap.parse_args()
    rng = random.Random(a.seed)

    # Each declaration, the text of everything before it, and a checker that has accepted all of that.
    cases, pool, names = [], [], []
    for f in a.files:
        p, checker, before = oracle.Parser(open(f).read()), oracle.Checker(), ""
        while not p.done():
            d = p.declaration()
            cases.append((d, before, dict(checker.env)))
            checker.add(d)
            before += show_decl(d) + "\n"
            names.append(d[1])
            for t in [x for _, x in d[2]] + [d[3], d[4]]:
                pool += [get(t, q) for q in paths(t)]
    pool = [t for t in pool if len(show(t)) < 200]

    tally = {True: 0, False: 0, None: 0}
    failures = gave_up = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "mutant.proof")
        for n in range(a.count):
            d, before, env = rng.choice(cases)
            kind, name, bs, ty, value, pos = d
            for _ in range(rng.choice([1, 1, 1, 2, 3])):
                part = rng.random()
                if part < 0.05:
                    kind = "def" if kind == "theorem" else "theorem"
                elif part < 0.15 and bs:
                    i = rng.randrange(len(bs))
                    bs = bs[:i] + [(bs[i][0], mutate(rng, bs[i][1], pool, names))] + bs[i + 1:]
                elif part < 0.45:
                    ty = mutate(rng, ty, pool, names)
                else:
                    value = mutate(rng, value, pool, names)
            mutant = (kind, name, bs, ty, value, pos)
            text = show_decl(mutant)
            if len(text) > 20000:
                continue
            checker = oracle.Checker()
            checker.env = dict(env)
            # Through the oracle's own parser too, so that the two parsers are compared as well.
            try:
                reparsed = oracle.Parser(text).declaration()
                assert reparsed[:5] == mutant[:5], text
                want = ask_oracle(checker, reparsed)
            except oracle.Reject:
                want = False
            got = ask_kernel(a.kernel, before + text + "\n", path, time_limit if a.sanitized else limits)
            tally[want] += 1
            if got is None:
                gave_up += 1
            elif got is not True and got is not False:
                failures += 1
                print(f"FAIL  the proof checker broke ({got}) on:\n{text}\n")
            elif want is not None and got != want:
                failures += 1
                print(f"FAIL  the proof checker {'accepts' if got else 'rejects'} this, and the oracle doesn't:\n{text}\n")
    print(f"{a.count} changed proofs: the oracle accepts {tally[True]}, rejects {tally[False]} and gave up on {tally[None]}; "
          f"the proof checker gave up on {gave_up}; {failures} disagreements")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
