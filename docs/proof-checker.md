# The proof checker

The proof checker decides whether a term is a proof of a proposition. Everything else in Paradise that claims to have proved something has to convince it. It lives in `kernel/`, uses nothing from the compiler, and builds as its own program:

```sh
./build.sh
build/kernel check tests/accept_core.proof
```

It prints `proofs ok:` and exits with status 0 only if every declaration in the files passes. Anything else is a rejection.

> [!WARNING]
> The checker is itself unverified Paradise code, compiled by `stage0` and clang. Its contracts aren't proved. Inductive types aren't in yet.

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

`def` adds a definition, and `theorem` does the same but insists that its type is a proposition. `def f (x : A) : B := t` is short for `def f : (x : A) -> B := fun (x : A) => t`. A declaration can only use the ones before it, so nothing can refer to itself. Comments start with `#`.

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

So `Prop` is impredicative and strict, like Rocq's `SProp`: a proposition can quantify over any universe, and its proofs carry no information, so they can be erased. `Type` is predicative.

## How it works

The checker computes with values instead of rewriting terms (normalization by evaluation). `kernel/eval.para` evaluates a term in an environment that maps its variables to values. A function is kept as its body with its environment, and the checker looks under a binder by applying it to a fresh variable. Terms use de Bruijn indices, and values use de Bruijn levels, so nothing is ever renamed or shifted.

A value is a proof when its type is a proposition. That is decided from the head of the value: a variable carries its type, a declaration records whether it is a proof, and a function or an application is a proof exactly when its head is. Conversion first compares two values by structure, and where they differ it accepts them if both are proofs. Proofs are never unfolded.

`kernel/check.para` has the typing rules, in the usual two directions: `infer` finds the type of a term, and `check_term` checks a term against a type, which is how a function gets checked against a function type without its body's type being read back into a term.

## What is trusted

- The rules above, and that they are consistent.
- `kernel/term.para`, `eval.para` and `check.para`.
- `kernel/syntax.para`, as far as it must turn the text of a statement into the term it means. `kernel/show.para` only prints error messages.
- `stage0`, clang and the runtime, until Paradise compiles itself.

## Tests

`python3 tests/run.py` runs all of these except the last, and runs the proof checker twice: as built, and with the address and undefined-behaviour sanitizers, because a memory error or an overflow inside the checker could make it accept something false.

- `tests/accept_*.proof` must pass.
- In `tests/reject_*.proof`, every line marked `#!` must be rejected with that message, and no other line may be.
- `tests/oracle.py` is a second checker, in Python, written separately from the rules above. It works differently on purpose: it rewrites terms by substitution, and it finds proofs by working out their types. It is slow and only for tests.
- `tests/fuzz.py` damages the accepted proofs at random and requires the two checkers to agree on each result. About one damaged proof in ten is still a proof.
- `tests/mutants.py` tests the tests. It plants one bug at a time in a copy of the checker, such as a dropped universe check, and reports any that the files above don't catch. It takes a few minutes.

The checker recurses as deep as the proof it is given, so compiled programs run on a 1 GB stack. A program that still runs out stops with `out of stack` and exit status 134, as it does when it runs out of memory. That is a failure to answer, and never an answer.

## Not there yet

- Inductive types and recursors.
- Universe polymorphism and cumulativity. A definition that should work in several universes has to be repeated.
- Axioms. Every theorem is proved from nothing.
- Error messages show types with every definition unfolded, and give the declaration but not the place inside it.
