# The proof checker

The proof checker decides whether a term is a proof of a proposition. Everything else in Paradise that claims to have proved something has to convince it. It lives in `kernel/`, uses nothing from the compiler, and builds as its own program:

```sh
./build.sh
build/kernel check tests/accept_core.proof
```

It prints `proofs ok:` and exits with status 0 only if every declaration in the files passes. Anything else is a rejection.

> [!WARNING]
> The checker is itself unverified Paradise code, compiled by `stage0` and clang. Its contracts aren't proved.

## The language

```
def id (A : Type) (x : A) : A := x
def Eq (A : Type) (a b : A) : Prop := (P : A -> Prop) -> P a -> P b
theorem refl (A : Type) (a : A) : Eq A a a := fun (P : A -> Prop) (h : P a) => h
```

| Term | Meaning |
|---|---|
| `Prop` | The universe of propositions |
| `Type`, `Type 1`, ... | The universes of data. `Type` is `Type 0` |
| `(x : A) -> B`, `A -> B` | The type of functions from `A` to `B`, where `B` may mention `x` |
| `fun (x : A) => t` | A function |
| `f a` | Application |
| `let x : A := v in t` | A local definition |
| `Nat.rec[Type]`, `Nat.rec[Prop]` | The recursor of an inductive type, and the universe that it computes into |

`def` adds a definition, and `theorem` does the same but insists that its type is a proposition. `def f (x : A) : B := t` is short for `def f : (x : A) -> B := fun (x : A) => t`. A declaration can only use the ones before it, so nothing can refer to itself. Comments start with `#`.

`inductive` adds a type together with the only ways to make its values:

```
inductive Nat : Type
| zero : Nat
| succ : Nat -> Nat

inductive Vec (A : Type) : Nat -> Type
| nil : Vec A Nat.zero
| cons (n : Nat) (x : A) (xs : Vec A n) : Vec A (Nat.succ n)

def add (m n : Nat) : Nat := Nat.rec[Type] (fun (k : Nat) => Nat) m (fun (k : Nat) (sum : Nat) => Nat.succ sum) n
```

The binders before the colon are the type's parameters, which stay the same throughout, and the arguments after it are its indices, which each constructor chooses. A constructor is called by its type's name and its own, and takes the parameters first: `Vec.cons Nat n x xs`.

There are no implicit arguments and no inference. Proofs are meant to be written by the prover, not by hand.

## The rules

The universes are `Prop` and `Type n` for each `n` from 0.

| Term | Its type | When |
|---|---|---|
| `Prop` | `Type 0` | |
| `Type n` | `Type (n + 1)` | |
| `(x : A) -> B` | `Prop` | `B` is in `Prop`, whatever universe `A` is in |
| `(x : A) -> B` | `Type (max m n)` | `A` is in `Type m` and `B` is in `Type n` |
| `(x : A) -> B` | `Type n` | `A` is in `Prop` and `B` is in `Type n` |
| `fun (x : A) => t` | `(x : A) -> B` | `A` is in some universe, and `t` has type `B` given `x : A` |
| `f a` | `B` with `a` for `x` | `f` has type `(x : A) -> B` and `a` has type `A` |
| `let x : A := v in t` | the type of `t`, with `v` for `x` | `A` is in some universe and `v` has type `A` |

A term of type `A` also has type `B` when `A` and `B` are equal by definition, and in no other case. In particular a type in one universe is not in the next one up, and a proposition is not a type in `Type 0`.

Two terms are equal by definition when computing them fully gives the same result, where computing means:

- applying functions: `(fun (x : A) => t) a` is `t` with `a` for `x`
- unfolding definitions and `let`
- wrapping: `fun (x : A) => f x` is `f`
- **proof irrelevance:** any two proofs of the same proposition are equal

- recursors: a recursor applied to a constructor is that constructor's case, as described below

So `Prop` is impredicative and strict, like Rocq's `SProp`: a proposition can quantify over any universe, and its proofs carry no information, so they can be erased. `Type` is predicative.

### Inductive types

A declaration `inductive T (params) : (indices) -> S`, where `S` is `Prop` or `Type n`, is accepted when every constructor `c : (args) -> T params indices` passes these checks. They read the declaration as it is written and compute nothing, so a type that would pass only after unfolding a definition is rejected.

| Check | Why |
|---|---|
| The constructor's type ends in `T`, applied to its parameters exactly as declared and to all its indices | A constructor of `List A` makes a `List A` and nothing else |
| **Strict positivity:** an argument's type that uses `T` is `T params indices`, or a function into that whose own arguments don't use `T` | With `mk : (T -> False) -> T` there is a proof of `False` |
| `T` isn't used in its own indices, or as an argument of another type such as `List T` | The first is unsound, and the second needs nested types, which aren't in |
| If `S` is `Type n`, each argument's type is in `Type n` or below, or in `Prop` | A type that holds every type of its own universe gives `Type : Type` again |
| The other constructors of `T` and its recursor aren't used | They don't exist until the declaration is complete |

A proposition's arguments can come from any universe, which is safe because of the limit on its recursor below.

Each inductive type gets a recursor, `T.rec[S']`, which is how functions out of `T` are defined and how induction is done. `S'` is the universe that the result is in. Its type is

```
T.rec[S'] : (params) -> (motive : (indices) -> T params indices -> S') ->
            (a case for each constructor) -> (indices) -> (x : T params indices) -> motive indices x
```

where the case for `c` takes the arguments of `c` and then, for each argument that is itself in `T`, the result for it, and gives `motive indices (c params args)`. For `Nat`:

```
Nat.rec[S'] : (motive : Nat -> S') -> motive Nat.zero ->
              ((n : Nat) -> motive n -> motive (Nat.succ n)) -> (x : Nat) -> motive x
```

A recursor applied to a constructor computes to that constructor's case: `Nat.rec[S'] m z s (Nat.succ n)` is `s n (Nat.rec[S'] m z s n)`. For an argument that is a function into `T`, the result is the function that gives the result for each value.

**Proofs can only be taken apart to make other proofs.** If `T` is in `Prop` and has a constructor, the only recursor it has is `T.rec[Prop]`. This is the strict limit that keeps proofs free of information: `Exists.rec[Type]` would get the witness out of a proof, and `Or.rec[Type]` would tell which side was proved, and then two proofs of one proposition could not be equal. A proposition without constructors, such as `False`, has no proofs to take apart, so `False.rec[Type]` is allowed and anything follows from it.

This is tighter than Rocq's `Prop` and Lean, which also let some propositions with one constructor compute into data. Here an equality can't be used to turn a `Vec A n` into a `Vec A m`, and there is no recursion into data on a proof that something is well-founded. In return a recursor never has to compute on a proof that isn't written as a constructor, which is what makes conversion undecidable in Lean.

There is no rule that a type with one constructor has one value: `u` and `Unit.star` can be proved equal with `Unit.rec`, but they aren't equal by definition.

## How it works

The checker computes with values instead of rewriting terms (normalization by evaluation). `kernel/eval.para` evaluates a term in an environment that maps its variables to values. A function is kept as its body with its environment, and the checker looks under a binder by applying it to a fresh variable. Terms use de Bruijn indices, and values use de Bruijn levels, so nothing is ever renamed or shifted.

A value is a proof when its type is a proposition. That is decided from the head of the value: a variable carries its type, a declaration records whether it is a proof, and a function or an application is a proof exactly when its head is. Conversion first compares two values by structure, and where they differ it accepts them if both are proofs. Proofs are never unfolded.

`kernel/check.para` has the typing rules, in the usual two directions: `infer` finds the type of a term, and `check_term` checks a term against a type, which is how a function gets checked against a function type without its body's type being read back into a term.

`kernel/inductive.para` checks inductive declarations and makes two things for each: the recursor's type, and for each constructor a term that says what the recursor computes to on it. Both are built by evaluating the constructor's type with fresh variables and reading the result back, so they need no index arithmetic. The recursor's type is then checked like any other term, as a guard against mistakes in building it.

## What is trusted

- The rules above, and that they are consistent.
- `kernel/term.para`, `eval.para`, `check.para` and `inductive.para`.
- `kernel/syntax.para`, as far as it must turn the text of a statement into the term it means. `kernel/show.para` only prints error messages.
- `stage0`, clang and the runtime, until Paradise compiles itself.

## Tests

`build/test` runs all of these except the last, and runs the proof checker twice: as built, and with the address and undefined-behaviour sanitizers, because a memory error or an overflow inside the checker could make it accept something false.

- `tests/accept_*.proof` must pass.
- In `tests/reject_*.proof`, every line marked `#!` must be rejected with that message, and no other line may be.
- `tests/second/` is a second checker, written separately from the rules above. It shares no code with `kernel/` and works differently on purpose: it rewrites terms by substitution, it finds proofs by working out their types, and it builds recursors out of terms with named holes. It must reject the same lines and accept the same files, apart from the two files named `deep`, which take it too much memory. It is only for tests.
- `build/fuzz`, from `tests/tools/fuzz.para`, damages the accepted proofs at random and requires the two checkers to agree on each result. About one damaged proof in seven is still a proof. It also makes up inductive types, about half of which break one of the rules.
- `build/mutants`, from `tests/tools/mutants.para`, tests the tests. It plants one bug at a time in a copy of the checker, such as a dropped universe check or a positivity check that looks at too little, and reports any that the files above don't catch. It takes about a quarter of an hour.

The second checker and these tools are Paradise programs, so `stage0`, clang and the runtime compile them as they compile the checker. A fault there that misleads both checkers in the same way would go unnoticed.

The checker recurses as deep as the proof it is given, so compiled programs run on a 1 GB stack. A program that still runs out stops with `out of stack` and exit status 134, as it does when it runs out of memory. That is a failure to answer, and never an answer.

## Not there yet

- Inductive types that are defined together, or that are used inside another type in their own declaration, such as a tree whose node holds a `List` of trees.
- Universe polymorphism and cumulativity. A definition or an inductive type that should work in several universes has to be repeated.
- Axioms. Every theorem is proved from nothing.
- Laziness. The checker computes both sides of a comparison in full before it looks at them, and `stage0` never frees memory. A proof that mentions a very large computation, such as a million-step one on numbers written as functions, can run the checker out of time or memory even when it is plainly wrong. It then stops without an answer, which the fuzzer reports as giving up.
- Error messages show types with every definition unfolded, and give the declaration but not the place inside it.
