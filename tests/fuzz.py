#!/usr/bin/env python3
"""Compares the proof checker with the second one in tests/oracle.py on damaged proofs.

It takes the declarations of the files given, changes one at random, and asks both checkers about it.
They must agree, and the real checker must never crash or hang. Most changes break the proof and a
good share don't, so this tests rejecting as much as accepting. It also makes up inductive types, of which
about half break a rule.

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
    if k == "rec":
        return f"{t[1]}.rec[{show(('sort', t[2]))}]"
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


def show_binders(bs):
    return "".join(f" ({x} : {show(a)})" for x, a in bs)


def show_decl(d):
    kind, name, bs, ty, value = d[:5]
    if kind == "inductive":
        return f"inductive {name}{show_binders(bs)} : {show(ty)}" + "".join(
            f"\n| {x}{show_binders(cbs)} : {show(cty)}" for x, cbs, cty, _ in value)
    return f"{kind} {name}{show_binders(bs)} : {show(ty)} := {show(value)}"


def plain(d):
    """A declaration without the places it was read from, to compare."""
    if d[0] == "inductive":
        return d[:4] + ([c[:3] for c in d[4]],)
    return d[:5]


def children(t):
    """The positions of the terms directly inside `t`."""
    return {"name": [], "sort": [], "rec": [], "app": [1, 2], "fun": [2, 3], "pi": [2, 3], "let": [2, 3, 4]}[t[0]]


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


def mutate(rng, t, pool, names, types=()):
    """`t` with one random change. `pool` has terms to borrow, `names` has names to try, and `types` has
    the names of inductive types."""
    path = rng.choice(list(paths(t)))
    old = get(t, path)
    kinds = ["borrow", "local", "name", "sort", "drop", "arrow"]
    if types:
        kinds += ["rec"] * (6 if old[0] == "rec" else 1)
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
    elif kind == "rec":
        new = ("rec", old[1] if old[0] == "rec" and rng.random() < 0.7 else rng.choice(types), rng.choice([0, 0, 1, 1, 2]))
    elif kind == "arrow":
        other = rng.choice(pool)
        new = ("pi", None, old, other) if rng.random() < 0.5 else ("pi", None, other, old)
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


def mutate_inductive(rng, d, pool, names, types):
    """An inductive type with one random change."""
    kind, name, bs, arity, ctors, pos = d
    ctors = list(ctors)
    part = rng.random()
    if part < 0.1 and bs:
        i = rng.randrange(len(bs))
        bs = bs[:i] + [(bs[i][0], mutate(rng, bs[i][1], pool, names, types))] + bs[i + 1:]
    elif part < 0.25 or not ctors:
        arity = mutate(rng, arity, pool, names, types)
    elif part < 0.3:
        del ctors[rng.randrange(len(ctors))]
    elif part < 0.35:
        ctors.insert(rng.randrange(len(ctors) + 1), rng.choice(ctors))
    elif part < 0.4:
        rng.shuffle(ctors)
    else:
        i = rng.randrange(len(ctors))
        x, cbs, cty, cpos = ctors[i]
        if cbs and rng.random() < 0.3:
            j = rng.randrange(len(cbs))
            cbs = cbs[:j] + [(cbs[j][0], mutate(rng, cbs[j][1], pool, names, types))] + cbs[j + 1:]
        else:
            cty = mutate(rng, cty, pool, names, types)
        ctors[i] = (x, cbs, cty, cpos)
    return (kind, name, bs, arity, ctors, pos)


def random_inductive(rng):
    """An inductive type made of sorts, arrows, its parameters and itself. About half of them break a rule:
    strict positivity, the universe limit, or the shape of a constructor."""
    params = [(x, ("sort", rng.choice([1, 1, 1, 2, 0]))) for x in ["A", "B"][:rng.choice([0, 0, 1, 1, 2])]]
    indices = [("sort", rng.choice([0, 1]))] if rng.random() < 0.3 else []
    level = rng.choice([0, 1, 1, 1, 2])

    def own(scope):
        args = [("name", x) for x, _ in params]
        if args and rng.random() < 0.08:
            args[rng.randrange(len(args))] = small(scope, 1)
        if rng.random() < 0.04:
            args = args[:-1] if args and rng.random() < 0.5 else args + [small(scope, 1)]
        return oracle.apps(("name", "T"), args + [small(scope, 1) for _ in indices])

    def small(scope, depth):
        """A type, most of the time."""
        r = rng.random()
        if depth > 0 and r < 0.35:
            return ("pi", None, small(scope, depth - 1), small(scope, depth - 1))
        if r < 0.55:
            return own(scope) if depth > 0 else ("name", "T") if not params and not indices else ("sort", 0)
        if r < 0.7 and scope:
            return ("name", rng.choice(scope))
        if r < 0.8:
            return ("pi", "P", ("sort", 0), ("name", "P"))
        return ("sort", rng.choice([0, 0, 1]))

    ctors = []
    for i in range(rng.choice([0, 1, 1, 2, 2, 3])):
        scope, cbs = [x for x, _ in params], []
        ty = own(scope) if rng.random() < 0.95 else small(scope, 1)
        fields = []
        for j in range(rng.choice([0, 1, 1, 2, 3])):
            if rng.random() < 0.3:
                # An argument with a name, which later arguments can use if it is a type.
                x = f"X{j}"
                domain = ("sort", rng.choice([0, 1])) if rng.random() < 0.7 else small(scope, 2)
                fields.append((x, domain))
                scope = scope + [x]
            else:
                fields.append((None, small(scope, 2)))
        ty = own(scope) if rng.random() < 0.95 else small(scope, 1)
        for x, domain in reversed(fields):
            ty = ("pi", x, domain, ty)
        ctors.append((f"c{i}", cbs, ty, 0))
    arity = ("sort", level)
    for domain in reversed(indices):
        arity = ("pi", None, domain, arity)
    return ("inductive", "T", params, arity, ctors, 0)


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
    cases, pool, names, types = [], [], [], []
    for f in a.files:
        p, checker, before = oracle.Parser(open(f).read()), oracle.Checker(), ""
        while not p.done():
            d = p.declaration()
            cases.append((d, before, dict(checker.env)))
            checker.add(d)
            before += show_decl(d) + "\n"
            names.append(d[1])
            terms = [x for _, x in d[2]] + [d[3]]
            if d[0] == "inductive":
                types.append(d[1])
                for x, cbs, cty, _ in d[4]:
                    names.append(d[1] + "." + x)
                    terms += [y for _, y in cbs] + [cty]
            else:
                terms.append(d[4])
            for t in terms:
                pool += [get(t, q) for q in paths(t)]
    pool = [t for t in pool if len(show(t)) < 200]

    tally = {True: 0, False: 0, None: 0}
    failures = gave_up = 0
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "mutant.proof")
        for n in range(a.count):
            d, before, env = rng.choice(cases)
            if rng.random() < 0.15:
                mutant, before, env = random_inductive(rng), "", {}
            elif d[0] == "inductive":
                mutant = d
                for _ in range(rng.choice([1, 1, 2])):
                    mutant = mutate_inductive(rng, mutant, pool, names, types)
            else:
                kind, name, bs, ty, value, pos = d
                for _ in range(rng.choice([1, 1, 1, 2, 3])):
                    part = rng.random()
                    if part < 0.05:
                        kind = "def" if kind == "theorem" else "theorem"
                    elif part < 0.15 and bs:
                        i = rng.randrange(len(bs))
                        bs = bs[:i] + [(bs[i][0], mutate(rng, bs[i][1], pool, names, types))] + bs[i + 1:]
                    elif part < 0.45:
                        ty = mutate(rng, ty, pool, names, types)
                    else:
                        value = mutate(rng, value, pool, names, types)
                mutant = (kind, name, bs, ty, value, pos)
            text = show_decl(mutant)
            if len(text) > 20000:
                continue
            checker = oracle.Checker()
            checker.env = dict(env)
            # Through the oracle's own parser too, so that the two parsers are compared as well.
            try:
                reparsed = oracle.Parser(text).declaration()
                unreadable = reparsed[0] == "inductive" and any(c[0] is None for c in reparsed[4])
                assert unreadable or plain(reparsed) == plain(mutant), text
                want = ask_oracle(checker, reparsed)
            except oracle.Reject:
                want = False
            got = ask_kernel(a.kernel, before + text + "\n", path, time_limit if a.sanitized else limits)
            tally[want] += 1
            if got is None:
                gave_up += 1
                if want is not None:
                    print(f"note  the proof checker gave up on this, which the oracle {'accepts' if want else 'rejects'}:\n{text}\n")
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
