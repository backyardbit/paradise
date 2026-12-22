# Design

Paradise is for code that agents write and people trust. The agent writes the code, contracts and proofs. A person reviews the contracts, and the compiler checks everything else.

## Settled decisions

| Decision | Why |
|---|---|
| Everything is written in Paradise: compiler, prover, proof checker and backend | The project owns its whole trusted base. No Z3, Lean or other outside prover, even as a fallback |
| The proof checker is a dependent type theory | Chosen over higher-order logic |
| `Prop` is separate and proof-irrelevant, with strict limits on eliminating proofs into data, like Rocq's `SProp` | Proofs can be erased, and conversion checking should stay decidable, so the checker always answers |
| Compiled machine code is proved correct against a model of ARM64, with x86-64 later | Clang isn't proved, so C can only be scaffolding |
| Integer overflow, division by zero and out-of-bounds access are proof obligations | Proved code needs no runtime checks |
| `int` is 64 bits in code and unbounded in contracts | Contracts should say what is meant, not how it wraps |
| Lists move, parameters are read-only unless `mut`, `mut` arguments can't overlap, and a list can't change while a loop goes over it | Rules out aliasing, so a write to one list can't affect another and proofs stay simple |
| `mut` is written on parameters, not at calls | It is part of the contract, and calls still look like Python |
| Enum values are immutable and shared, with reference counting later | Cheap copies of trees. They can't form cycles, so counting is enough |
| Calls that change their arguments need their own statement, or can be an `if` or `while` condition | One clear order of effects |

## Roadmap

1. Lexer, parser and type checker. Done.
2. `enum` and `match`. Done.
3. **Proof checker.** Dependent functions, a predicative hierarchy of universes, strict `Prop`, inductive types with recursors, definitions, and conversion by normalization. Keep it small, and independent of the rest of the compiler. Working: [proof-checker.md](proof-checker.md) has its rules and what it leaves out.
4. Prover. It searches for proofs and hands them to the checker, so it needn't be trusted.
5. Verifier. It turns contracts into propositions. `assume` blocks builds, and a `requires` that can never hold is an error. Failures also come in a structured format for agents.
6. ARM64 model, code generator, and the theorem that connects them.
7. The compiler builds itself, passes its own verifier, and `stage0` is deleted.
8. Tools that find weak contracts, by changing the code and seeing whether the proof still passes, and that list the contracts a change touches.

## What is trusted

At the end: the proof checker's logic and code, the ARM64 model, the meaning given to source programs, and the hardware. Until then, also `stage0`, clang and the C they produce.
