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

- **Contracts:** `requires`, `ensures` and `invariant` will be proved by an SMT solver (Z3) at compile time, then erased. `+`, `//` and `xs[i]` will need proof that they can't overflow, divide by zero or go out of bounds, so the compiled code won't need to check.
- **Strong static types:** there are no implicit conversions that could lose data, no truthiness and no null. `type UserId = int` makes a distinct type.
- **Ownership:** lists have one owner, and only `mut` parameters can be changed. There are no lifetimes and no garbage collector.
- **Self-hosted:** the compiler is written in Paradise. It will emit C, which clang turns into ARM64 or x86-64 code.

Paradise borrows ideas from [Rattle](https://github.com/anthropics/rattle) and CMU's C0.

## Status

| Part | State |
|---|---|
| Lexer, parser and type checker, in Paradise | Working |
| Verifier | Not started |
| C generator, in Paradise | Not started; `stage0` does this for now |

`stage0` is a small bootstrap compiler in Rust. It ignores contracts and never frees memory, and it will be deleted once Paradise can compile itself.

## Building

You need clang, Rust and Python 3. It has only been tried on macOS on Apple silicon.

```sh
./build.sh
build/paradise check examples/binary_search.para
python3 tests/run.py
```
