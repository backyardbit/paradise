# Paradise

A compiled language with Python's syntax and formal verification built in. You state what your code must do, and the compiler proves it, instead of you writing unit tests.

> [!WARNING]
> Paradise is at an early stage, and **the verifier doesn't exist yet**. Contracts are parsed and type-checked, but not proved.

```python
def binary_search(xs: list[int], target: int) -> int:
    requires is_sorted(xs)
    ensures -1 <= result < len(xs)
    ensures result >= 0 implies xs[result] == target
    ensures result == -1 implies all(x != target for x in xs)
    ...
```

## Design

- **Contracts:** `requires`, `ensures` and `invariant` are proved at compile time, then erased. `+`, `//` and `xs[i]` need proof that they can't overflow, divide by zero or go out of bounds, so the compiled code doesn't check.
- **Its own proof checker:** a small dependent type theory, written in Paradise. No outside solver or proof assistant.
- **Proved down to machine code:** the goal is a theorem that the emitted ARM64 code does only what the source allows.
- **Self-hosted:** the compiler, prover and proof checker are all written in Paradise.
- **Strong static types:** no implicit conversions that could lose data, no truthiness and no null. `type UserId = int` makes a distinct type.
- **Ownership:** lists have one owner, and only `mut` parameters can be changed. Enum values never change, so they can be shared freely. There are no lifetimes and no garbage collector.

[docs/design.md](docs/design.md) has the reasoning and the roadmap. Paradise borrows ideas from [Rattle](https://github.com/anthropics/rattle) and CMU's C0.

## Status

| Part | State |
|---|---|
| Lexer, parser and type checker, in Paradise | Working |
| Proof checker, in Paradise | Working, and itself unproved: see [docs/proof-checker.md](docs/proof-checker.md) |
| Prover and verifier | Not started, so contracts aren't proved yet |
| ARM64 backend | Not started; `stage0` emits C for now |

`stage0` is a small bootstrap compiler in Rust. It ignores contracts and never frees memory, and it will be deleted once Paradise can compile itself.

## Building

You need clang, Rust and Python 3.

```sh
./build.sh
build/paradise check examples/binary_search.para
python3 tests/run.py
```

## License

Apache 2.0 with the LLVM exception, so programs built with Paradise don't have to include the notice. See [LICENSE](LICENSE).
