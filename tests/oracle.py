#!/usr/bin/env python3
"""A second proof checker, for testing the real one in kernel/.

It was written separately from the rules in docs/proof-checker.md and works differently: it rewrites
terms by substitution, and it finds proofs by working out their types. Where the two disagree, one of
them is wrong. It is slow, it is not part of Paradise, and nothing may rely on it for a proof.

    python3 tests/oracle.py FILE.proof...     prints the line of each declaration it rejects
"""
import sys

sys.setrecursionlimit(200000)

MAX_LEVEL = 1000000
KEYWORDS = {"def", "theorem", "fun", "let", "in", "Prop", "Type"}
STARTERS = {"def", "theorem"}


class Reject(Exception):
    pass


# ---- Text to syntax trees that still have names
#
# ("name", x)  ("sort", level)  ("app", f, a)  ("fun", x, A, body)  ("pi", x or None, A, B)  ("let", x, A, v, body)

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
        elif c in "():":
            out.append(("symbol", c, i))
            i += 1
        else:
            out.append(("bad", c, i))
            i += 1
    out.append(("end", "", len(text)))
    return out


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

    def atom(self):
        if self.eat("("):
            t = self.term()
            self.expect(")")
            return t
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
        if self.name_ahead():
            return ("name", self.name())
        raise Reject("expected a term")

    def declaration(self):
        """One declaration, or a Reject after moving on to the next one."""
        start = self.i
        try:
            if not (self.at("def") or self.at("theorem")):
                self.i += 1
                raise Reject("expected a declaration")
            kind = self.peek()[1]
            self.i += 1
            name = self.name()
            bs = self.binders()
            self.expect(":")
            ty = self.term()
            self.expect(":=")
            value = self.term()
            if not (self.peek()[0] == "end" or self.at("def") or self.at("theorem")):
                raise Reject("expected the next declaration")
            return (kind, name, bs, ty, value, self.toks[start][2])
        except Reject as e:
            while not (self.peek()[0] == "end" or self.at("def") or self.at("theorem")):
                self.i += 1
            e.pos = self.toks[start][2]
            raise

    def done(self):
        return self.peek()[0] == "end"


# ---- Core terms, with variables as distances to their binders
#
# ("var", i)  ("sort", level)  ("const", name)  ("pi", A, B)  ("lam", A, body)  ("app", f, a)  ("let", A, v, body)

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
    if k in ("sort", "const"):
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
    if k in ("sort", "const"):
        return t
    if k == "app":
        return ("app", subst(t[1], s, j), subst(t[2], s, j))
    if k in ("pi", "lam"):
        return (k, subst(t[1], s, j), subst(t[2], s, j + 1))
    return ("let", subst(t[1], s, j), subst(t[2], s, j), subst(t[3], s, j + 1))


class Checker:
    def __init__(self):
        self.env = {}  # name -> (type, value)

    def whnf(self, t):
        """Computes until the outside of `t` is settled."""
        while True:
            k = t[0]
            if k == "app":
                f = self.whnf(t[1])
                if f[0] != "lam":
                    return t if f is t[1] else ("app", f, t[2])
                t = subst(f[2], t[2])
            elif k == "const":
                t = self.env[t[1]][1]
            elif k == "let":
                t = subst(t[3], t[2])
            else:
                return t

    def type_of(self, ctx, t):
        """The type of a term that is already known to have one."""
        k = t[0]
        if k == "var":
            return lift(ctx[-1 - t[1]], t[1] + 1)
        if k == "sort":
            return ("sort", t[1] + 1)
        if k == "const":
            return self.env[t[1]][0]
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
        return a[0] == "var" and a == b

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
            return self.env[t[1]][0]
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
        kind, name, bs, ty, value = decl[:5]
        if name in self.env:
            raise Reject("already defined")
        for x, a in reversed(bs):
            ty, value = ("pi", x, a, ty), ("fun", x, a, value)
        ty, value = resolve(ty, [], self.env), resolve(value, [], self.env)
        level = self.sort_of([], ty)
        if kind == "theorem" and level != 0:
            raise Reject("not a proposition")
        self.check([], value, ty)
        self.env[name] = (ty, value)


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
