#!/usr/bin/env python3
"""A second proof checker, for testing the real one in kernel/.

It was written separately from the rules in docs/proof-checker.md and works differently: it rewrites
terms by substitution, and it finds proofs by working out their types. Where the two disagree, one of
them is wrong. It is slow, it is not part of Paradise, and nothing may rely on it for a proof.

    python3 tests/oracle.py FILE.proof...     prints the line of each declaration it rejects
"""
import itertools
import sys

sys.setrecursionlimit(200000)

MAX_LEVEL = 1000000
KEYWORDS = {"def", "theorem", "inductive", "fun", "let", "in", "Prop", "Type"}
STARTERS = {"def", "theorem", "inductive"}


class Reject(Exception):
    pass


# ---- Text to syntax trees that still have names
#
# ("name", x)  ("sort", level)  ("app", f, a)  ("fun", x, A, body)  ("pi", x or None, A, B)  ("let", x, A, v, body)
# ("rec", T, level) is the recursor `T.rec[...]` of the inductive type T.

def tokens(text):
    out, i = [], 0
    while i < len(text):
        c = text[i]
        if c in " \n\r\t":
            i += 1
        elif c == "#":
            while i < len(text) and text[i] != "\n":
                i += 1
        elif c.isascii() and (c.isalpha() or c == "_"):
            j = i
            while j < len(text) and text[j].isascii() and (text[j].isalnum() or text[j] in "_.'"):
                j += 1
            out.append(("name", text[i:j], i))
            i = j
        elif c.isascii() and c.isdigit():
            j = i
            while j < len(text) and text[j].isascii() and text[j].isdigit():
                j += 1
            out.append(("number", text[i:j], i))
            i = j
        elif text[i:i + 2] in (":=", "->", "=>"):
            out.append(("symbol", text[i:i + 2], i))
            i += 2
        elif c in "():[]|":
            out.append(("symbol", c, i))
            i += 1
        else:
            out.append(("bad", c, i))
            i += 1
    out.append(("end", "", len(text)))
    return out


def for_recursor(name):
    """Whether the name is kept for a recursor, and so can't be declared."""
    return len(name) > 4 and name.endswith(".rec")


class Parser:
    def __init__(self, text):
        self.toks = tokens(text)
        self.i = 0

    def peek(self, ahead=0):
        return self.toks[min(self.i + ahead, len(self.toks) - 1)]

    def at(self, s, ahead=0):
        kind, text, _ = self.peek(ahead)
        return kind in ("name", "symbol") and text == s

    def name_ahead(self, ahead=0):
        kind, text, _ = self.peek(ahead)
        return kind == "name" and text not in KEYWORDS

    def eat(self, s):
        if self.at(s):
            self.i += 1
            return True
        return False

    def expect(self, s):
        if not self.eat(s):
            raise Reject("expected " + s)

    def name(self):
        if not self.name_ahead():
            raise Reject("expected a name")
        self.i += 1
        return self.toks[self.i - 1][1]

    def binder_ahead(self):
        if not self.at("(") or not self.name_ahead(1):
            return False
        n = 1
        while self.name_ahead(n):
            n += 1
        return self.at(":", n)

    def binders(self):
        out = []
        while self.binder_ahead():
            self.i += 1
            names = []
            while self.name_ahead():
                names.append(self.name())
            self.expect(":")
            domain = self.term()
            self.expect(")")
            out += [(x, domain) for x in names]
        return out

    def term(self):
        if self.eat("fun"):
            if not self.binder_ahead():
                raise Reject("expected a parameter")
            bs = self.binders()
            self.expect("=>")
            body = self.term()
            for x, a in reversed(bs):
                body = ("fun", x, a, body)
            return body
        if self.eat("let"):
            x = self.name()
            self.expect(":")
            a = self.term()
            self.expect(":=")
            v = self.term()
            self.expect("in")
            return ("let", x, a, v, self.term())
        if self.binder_ahead():
            bs = self.binders()
            self.expect("->")
            body = self.term()
            for x, a in reversed(bs):
                body = ("pi", x, a, body)
            return body
        left = self.application()
        if self.eat("->"):
            return ("pi", None, left, self.term())
        return left

    def atom_ahead(self):
        return self.name_ahead() or self.at("(") or self.at("Prop") or self.at("Type")

    def application(self):
        f = self.atom()
        while self.atom_ahead():
            f = ("app", f, self.atom())
        return f

    def sort(self):
        if self.eat("Prop"):
            return ("sort", 0)
        if self.eat("Type"):
            level = 0
            if self.peek()[0] == "number":
                level = int(self.peek()[1])
                if level >= MAX_LEVEL:
                    raise Reject("level too large")
                self.i += 1
            return ("sort", level + 1)
        raise Reject("expected a sort")

    def atom(self):
        if self.eat("("):
            t = self.term()
            self.expect(")")
            return t
        if self.at("Prop") or self.at("Type"):
            return self.sort()
        if self.name_ahead():
            x = self.name()
            if for_recursor(x) and self.eat("["):
                level = self.sort()[1]
                self.expect("]")
                return ("rec", x[:-4], level)
            return ("name", x)
        raise Reject("expected a term")

    def starter(self):
        return self.peek()[0] == "end" or any(self.at(s) for s in STARTERS)

    def skip(self):
        while not self.starter():
            self.i += 1

    def inductive(self, start):
        """An inductive type. A constructor that can't be read ends the list, as (None, why, None, where)."""
        name = self.name()
        bs = self.binders()
        self.expect(":")
        arity = self.term()
        if not (self.starter() or self.at("|")):
            raise Reject("expected a constructor")
        ctors = []
        while self.eat("|"):
            pos = self.toks[self.i - 1][2]
            try:
                x = self.name()
                cbs = self.binders()
                self.expect(":")
                ty = self.term()
                if not (self.starter() or self.at("|")):
                    raise Reject("expected a constructor")
                ctors.append((x, cbs, ty, pos))
            except Reject as e:
                ctors.append((None, str(e), None, pos))
                self.skip()
        return ("inductive", name, bs, arity, ctors, self.toks[start][2])

    def declaration(self):
        """One declaration, or a Reject after moving on to the next one."""
        start = self.i
        try:
            if not any(self.at(s) for s in STARTERS):
                self.i += 1
                raise Reject("expected a declaration")
            kind = self.peek()[1]
            self.i += 1
            if kind == "inductive":
                return self.inductive(start)
            name = self.name()
            bs = self.binders()
            self.expect(":")
            ty = self.term()
            self.expect(":=")
            value = self.term()
            if not self.starter():
                raise Reject("expected the next declaration")
            return (kind, name, bs, ty, value, self.toks[start][2])
        except Reject as e:
            self.skip()
            e.pos = self.toks[start][2]
            raise

    def done(self):
        return self.peek()[0] == "end"


# ---- Core terms, with variables as distances to their binders
#
# ("var", i)  ("sort", level)  ("const", name)  ("pi", A, B)  ("lam", A, body)  ("app", f, a)  ("let", A, v, body)
# ("rec", T, level) is a recursor. ("free", n) is a variable without a binder yet, used to build terms.

LEAVES = ("sort", "const", "rec", "free")


def resolve(t, scope, env):
    k = t[0]
    if k == "name":
        for i, x in enumerate(reversed(scope)):
            if x == t[1]:
                return ("var", i)
        if t[1] in env:
            return ("const", t[1])
        raise Reject("there is no " + t[1])
    if k == "sort":
        return t
    if k == "rec":
        if t[1] + ".rec" in scope or t[1] not in env or env[t[1]][0] != "ind":
            raise Reject("there is no " + t[1] + ".rec")
        return t
    if k == "app":
        return ("app", resolve(t[1], scope, env), resolve(t[2], scope, env))
    if k == "fun":
        return ("lam", resolve(t[2], scope, env), resolve(t[3], scope + [t[1]], env))
    if k == "pi":
        return ("pi", resolve(t[2], scope, env), resolve(t[3], scope + [t[1]], env))
    if k == "let":
        return ("let", resolve(t[2], scope, env), resolve(t[3], scope, env), resolve(t[4], scope + [t[1]], env))
    raise AssertionError(k)


def lift(t, n, cutoff=0):
    """Adds `n` binders between `t` and its free variables."""
    k = t[0]
    if k == "var":
        return ("var", t[1] + n) if t[1] >= cutoff else t
    if k in LEAVES:
        return t
    if k == "app":
        return ("app", lift(t[1], n, cutoff), lift(t[2], n, cutoff))
    if k in ("pi", "lam"):
        return (k, lift(t[1], n, cutoff), lift(t[2], n, cutoff + 1))
    return ("let", lift(t[1], n, cutoff), lift(t[2], n, cutoff), lift(t[3], n, cutoff + 1))


def subst(t, s, j=0):
    """`t` with `s` for variable `j`, which goes away."""
    k = t[0]
    if k == "var":
        if t[1] == j:
            return lift(s, j)
        return ("var", t[1] - 1) if t[1] > j else t
    if k in LEAVES:
        return t
    if k == "app":
        return ("app", subst(t[1], s, j), subst(t[2], s, j))
    if k in ("pi", "lam"):
        return (k, subst(t[1], s, j), subst(t[2], s, j + 1))
    return ("let", subst(t[1], s, j), subst(t[2], s, j), subst(t[3], s, j + 1))


def occurs(t, name):
    """Whether the declaration `name` or its recursor is used in `t`."""
    if t[0] in ("const", "rec"):
        return t[1] == name
    return any(occurs(x, name) for x in t[1:] if isinstance(x, tuple))


def spine(t):
    """What is applied, and the arguments in order."""
    args = []
    while t[0] == "app":
        args.append(t[2])
        t = t[1]
    return t, args[::-1]


def apps(f, args):
    for a in args:
        f = ("app", f, a)
    return f


def close(t, atom, depth=0):
    """`t` with the free variable `atom` bound by a binder put around it."""
    if t == atom:
        return ("var", depth)
    k = t[0]
    if k in LEAVES or k == "var":
        return t
    if k == "app":
        return ("app", close(t[1], atom, depth), close(t[2], atom, depth))
    if k in ("pi", "lam"):
        return (k, close(t[1], atom, depth), close(t[2], atom, depth + 1))
    return ("let", close(t[1], atom, depth), close(t[2], atom, depth), close(t[3], atom, depth + 1))


def pis(binders, body):
    """The function type that takes the (atom, type) pairs in `binders`, in order, to `body`."""
    for atom, domain in reversed(binders):
        body = ("pi", domain, close(body, atom))
    return body


class Checker:
    def __init__(self):
        # name -> ("def", type, value)
        #         ("ind", type, parameters, indices, level, names of the constructors or None while they are read)
        #         ("ctor", type, name of its inductive type, arguments after the parameters)
        self.env = {}
        self.atoms = itertools.count()
        self.recursors = {}

    def fresh(self):
        return ("free", next(self.atoms))

    def open(self, t, count):
        """The first `count` arguments of the function type `t` as (atom, type) pairs, and what is left."""
        out = []
        for _ in range(count):
            if t[0] != "pi":
                raise Reject("too few arguments")
            a = self.fresh()
            out.append((a, t[1]))
            t = subst(t[2], a)
        return out, t

    def whnf(self, t):
        """Computes until the outside of `t` is settled."""
        while True:
            k = t[0]
            if k == "app":
                f = self.whnf(t[1])
                if f[0] == "lam":
                    t = subst(f[2], t[2])
                    continue
                if f is not t[1]:
                    t = ("app", f, t[2])
                r = self.recurse(t)
                if r is None:
                    return t
                t = r
            elif k == "const" and self.env[t[1]][0] == "def":
                t = self.env[t[1]][2]
            elif k == "let":
                t = subst(t[3], t[2])
            else:
                return t

    def recurse(self, t):
        """One step of a recursor that has just received a constructor, or None.

        T.rec params motive cases indices (c params args)  becomes  case_c args results, with a result
        `fun bs => T.rec params motive cases indices' (arg bs)` for each arg of type `(bs) -> T params indices'`.
        """
        head, args = spine(t)
        if head[0] != "rec":
            return None
        _, _, n, m, _, ctors = self.env[head[1]]
        if len(args) != n + 1 + len(ctors) + m + 1:
            return None
        c, given = spine(self.whnf(args[-1]))
        if c[0] != "const" or c[1] not in ctors or len(given) != n + self.env[c[1]][3]:
            return None
        upto_cases = apps(head, args[:n + 1 + len(ctors)])
        out = apps(args[n + 1 + ctors.index(c[1])], given[n:])
        ty = self.env[c[1]][1]
        for p in args[:n]:
            ty = subst(ty[2], p)
        for x in given[n:]:
            if occurs(ty[1], head[1]):
                domains, last = [], ty[1]
                while last[0] == "pi":
                    domains.append(last[1])
                    last = last[2]
                depth = len(domains)
                again = apps(lift(upto_cases, depth), spine(last)[1][n:])
                r = ("app", again, apps(lift(x, depth), [("var", depth - 1 - i) for i in range(depth)]))
                for d in reversed(domains):
                    r = ("lam", d, r)
                out = ("app", out, r)
            ty = subst(ty[2], x)
        return out

    def rec_type(self, name, level):
        """(params) -> (motive : (indices) -> T params indices -> Sort level) -> (cases) ->
        (indices) -> (x : T params indices) -> motive indices x
        where the case for a constructor c is
        (args) -> (a result for each recursive arg) -> motive indices (c params args)
        and the result for an arg of type (bs) -> T params indices is of type (bs) -> motive indices (arg bs)."""
        entry = self.env[name]
        if self.recursors.get((name, level), (None,))[0] is entry:
            return self.recursors[name, level][1]
        _, ty, n, m, _, ctors = entry
        params, arity = self.open(ty, n)
        ps = [a for a, _ in params]
        applied = apps(("const", name), ps)
        motive, x = self.fresh(), self.fresh()
        indices, _ = self.open(arity, m)
        motive_type = pis(indices + [(x, apps(applied, [a for a, _ in indices]))], ("sort", level))
        cases = []
        for c in ctors:
            ct = self.env[c][1]
            for p in ps:
                ct = subst(ct[2], p)
            fields, results = [], []
            while ct[0] == "pi":
                f = self.fresh()
                fields.append((f, ct[1]))
                if occurs(ct[1], name):
                    bs, last = [], ct[1]
                    while last[0] == "pi":
                        b = self.fresh()
                        bs.append((b, last[1]))
                        last = subst(last[2], b)
                    got = ("app", apps(motive, spine(last)[1][n:]), apps(f, [b for b, _ in bs]))
                    results.append((self.fresh(), pis(bs, got)))
                ct = subst(ct[2], f)
            made = apps(("const", c), ps + [f for f, _ in fields])
            cases.append((self.fresh(), pis(fields + results, ("app", apps(motive, spine(ct)[1][n:]), made))))
        indices, _ = self.open(arity, m)
        ixs = [a for a, _ in indices]
        out = pis(params + [(motive, motive_type)] + cases + indices + [(x, apps(applied, ixs))],
                  ("app", apps(motive, ixs), x))
        self.recursors[name, level] = (entry, out)
        return out

    def type_of(self, ctx, t):
        """The type of a term that is already known to have one."""
        k = t[0]
        if k == "var":
            return lift(ctx[-1 - t[1]], t[1] + 1)
        if k == "sort":
            return ("sort", t[1] + 1)
        if k == "const":
            return self.env[t[1]][1]
        if k == "rec":
            return self.rec_type(t[1], t[2])
        if k == "pi":
            a = self.whnf(self.type_of(ctx, t[1]))[1]
            b = self.whnf(self.type_of(ctx + [t[1]], t[2]))[1]
            return ("sort", 0 if b == 0 else max(a, b))
        if k == "lam":
            return ("pi", t[1], self.type_of(ctx + [t[1]], t[2]))
        if k == "app":
            return subst(self.whnf(self.type_of(ctx, t[1]))[2], t[2])
        return self.type_of(ctx, subst(t[3], t[2]))

    def is_proof(self, ctx, t):
        """Whether the type of `t` is a proposition."""
        return self.whnf(self.type_of(ctx, self.type_of(ctx, t))) == ("sort", 0)

    def conv(self, ctx, a, b):
        """Whether two terms of one type, or two types, are equal by definition."""
        if a == b:
            return True
        if self.is_proof(ctx, a) and self.is_proof(ctx, b):
            return True
        a, b = self.whnf(a), self.whnf(b)
        if a == b:
            return True
        if a[0] == "lam" and b[0] == "lam":
            return self.conv(ctx, a[1], b[1]) and self.conv(ctx + [a[1]], a[2], b[2])
        if a[0] == "lam":
            return self.conv(ctx + [a[1]], a[2], ("app", lift(b, 1), ("var", 0)))
        if b[0] == "lam":
            return self.conv(ctx + [b[1]], ("app", lift(a, 1), ("var", 0)), b[2])
        if a[0] != b[0]:
            return False
        if a[0] == "sort":
            return a[1] == b[1]
        if a[0] == "pi":
            return self.conv(ctx, a[1], b[1]) and self.conv(ctx + [a[1]], a[2], b[2])
        if a[0] == "var":
            return a[1] == b[1]
        if a[0] == "app":
            # Stuck applications: the same thing applied to equal arguments.
            return self.conv_stuck(ctx, a[1], b[1]) and self.conv(ctx, a[2], b[2])
        return False

    def conv_stuck(self, ctx, a, b):
        if a[0] == "app" and b[0] == "app":
            return self.conv_stuck(ctx, a[1], b[1]) and self.conv(ctx, a[2], b[2])
        return a[0] in ("var", "const", "rec") and a == b

    def sort_of(self, ctx, t):
        s = self.whnf(self.infer(ctx, t))
        if s[0] != "sort":
            raise Reject("not a type")
        return s[1]

    def infer(self, ctx, t):
        k = t[0]
        if k == "var":
            return lift(ctx[-1 - t[1]], t[1] + 1)
        if k == "sort":
            if not 0 <= t[1] <= MAX_LEVEL:
                raise Reject("level too large")
            return ("sort", t[1] + 1)
        if k == "const":
            return self.env[t[1]][1]
        if k == "rec":
            entry = self.env.get(t[1])
            if entry is None or entry[0] != "ind" or entry[5] is None:
                raise Reject("no recursor yet")
            if not 0 <= t[2] <= MAX_LEVEL:
                raise Reject("level too large")
            # Proofs of a proposition can only be taken apart to make other proofs, unless there are none.
            if entry[4] == 0 and t[2] != 0 and entry[5]:
                raise Reject("a proposition's recursor computes into Prop only")
            return self.rec_type(t[1], t[2])
        if k == "pi":
            a = self.sort_of(ctx, t[1])
            b = self.sort_of(ctx + [t[1]], t[2])
            return ("sort", 0 if b == 0 else max(a, b))
        if k == "lam":
            self.sort_of(ctx, t[1])
            return ("pi", t[1], self.infer(ctx + [t[1]], t[2]))
        if k == "app":
            f = self.whnf(self.infer(ctx, t[1]))
            if f[0] != "pi":
                raise Reject("not a function")
            self.check(ctx, t[2], f[1])
            return subst(f[2], t[2])
        self.sort_of(ctx, t[1])
        self.check(ctx, t[2], t[1])
        return self.infer(ctx, subst(t[3], t[2]))

    def check(self, ctx, t, want):
        if not self.conv(ctx, self.infer(ctx, t), want):
            raise Reject("wrong type")

    def add(self, decl):
        """Adds a declaration, or raises Reject and leaves everything as it was."""
        if decl[0] == "inductive":
            return self.add_inductive(decl)
        kind, name, bs, ty, value = decl[:5]
        if name in self.env or for_recursor(name):
            raise Reject("already defined")
        for x, a in reversed(bs):
            ty, value = ("pi", x, a, ty), ("fun", x, a, value)
        ty, value = resolve(ty, [], self.env), resolve(value, [], self.env)
        level = self.sort_of([], ty)
        if kind == "theorem" and level != 0:
            raise Reject("not a proposition")
        self.check([], value, ty)
        self.env[name] = ("def", ty, value)

    def add_inductive(self, decl):
        _, name, bs, arity, ctors, _ = decl
        if name in self.env or for_recursor(name):
            raise Reject("already defined")
        before = self.env
        self.env = dict(before)
        try:
            ty = arity
            for x, a in reversed(bs):
                ty = ("pi", x, a, ty)
            ty = resolve(ty, [], self.env)
            self.sort_of([], ty)
            n, m, last = len(bs), 0, ty
            for _ in range(n):
                last = last[2]
            while last[0] == "pi":
                m, last = m + 1, last[2]
            if last[0] != "sort":
                raise Reject("an inductive type must be in a sort")
            self.env[name] = ("ind", ty, n, m, last[1], None)
            # The constructors join only at the end, so that none can be used in another's type.
            made = {}
            for x, cbs, cty, pos in ctors:
                try:
                    if x is None:
                        raise Reject(cbs)
                    full = name + "." + x
                    if full in self.env or full in made or for_recursor(full):
                        raise Reject("already defined")
                    for y, a in reversed(cbs):
                        cty = ("pi", y, a, cty)
                    cty = resolve(cty, [y for y, _ in bs], self.env)
                    fields = self.check_constructor(name, cty)
                    whole, domains = cty, ty
                    stack = []
                    for _ in range(n):
                        stack.append(domains[1])
                        domains = domains[2]
                    for d in reversed(stack):
                        whole = ("pi", d, whole)
                    made[full] = ("ctor", whole, name, fields)
                except Reject as e:
                    e.pos = pos
                    raise
            self.env.update(made)
            self.env[name] = ("ind", ty, n, m, last[1], tuple(made))
        except Reject:
            self.env = before
            raise

    def check_constructor(self, name, cty):
        """Checks a constructor's type, written in the scope of the parameters. Returns how many arguments it takes."""
        _, ty, n, m, level, _ = self.env[name]
        ctx, t = [], ty
        for _ in range(n):
            ctx.append(t[1])
            t = t[2]
        # Types and universes. An argument may not come from a universe above the type's own, except that
        # a proposition may hold anything.
        fields, t = 0, cty
        while t[0] == "pi":
            s = self.sort_of(ctx, t[1])
            if level != 0 and s > level:
                raise Reject("an argument is too large for the type")
            ctx, t, fields = ctx + [t[1]], t[2], fields + 1
        self.sort_of(ctx, t)
        # The shape, as written. The type must be what is made, with its parameters as declared and without
        # itself in its indices. An argument that uses the type must be of it, or a function that returns it and
        # takes nothing that uses it.
        params = [self.fresh() for _ in range(n)]
        t = cty
        for p in reversed(params):
            t = subst(t, p)

        def is_self(t):
            head, args = spine(t)
            if head != ("const", name) or len(args) != n + m or args[:n] != params:
                raise Reject("not the inductive type with its parameters")
            if any(occurs(a, name) for a in args[n:]):
                raise Reject("the type is used in its own indices")

        while t[0] == "pi":
            if occurs(t[1], name):
                d = t[1]
                while d[0] == "pi":
                    if occurs(d[1], name):
                        raise Reject("not strictly positive")
                    d = subst(d[2], self.fresh())
                is_self(d)
            t = subst(t[2], self.fresh())
        is_self(t)
        return fields


def check_text(text):
    """The positions of the declarations that are rejected, and how many are accepted."""
    p, c, bad, good = Parser(text), Checker(), [], 0
    while not p.done():
        start = p.peek()[2]
        try:
            c.add(p.declaration())
            good += 1
        except Reject as e:
            bad.append((getattr(e, "pos", start), str(e)))
    return bad, good


if __name__ == "__main__":
    text = "".join(open(f).read() + "\n" for f in sys.argv[1:])
    bad, good = check_text(text)
    for pos, why in bad:
        print(f"line {text.count(chr(10), 0, pos) + 1}: {why}")
    print(f"{good} accepted, {len(bad)} rejected")
    sys.exit(1 if bad else 0)
