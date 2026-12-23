# Working on Paradise

Read `docs/design.md` first. Its table of settled decisions is the project owner's; don't reopen them.

- **Everything is written in Paradise:** the compiler (under `compiler/`), the proof checker, and every tool around them, including test runners, fuzzers, second implementations to test against, and one-off scripts. Being for tests only is not an exception. When Paradise lacks what a tool needs, such as starting a process or random numbers, add that to `stage0/` and to the compiler, with tests, and then write the tool in Paradise.
- The only code in other languages is the scaffolding that roadmap step 7 deletes: `stage0/` (Rust), `runtime/` (C) and `build.sh`. Change it only to support a feature that Paradise code needs. The Python files in `tests/` are left over and are being ported to Paradise: add nothing to them, and add no new ones.
- The proof checker is in `kernel/` and builds as its own program. It must not use anything from `compiler/`. `docs/proof-checker.md` has its rules.
- `./build.sh` builds the compiler and the proof checker with stage 0, and `python3 tests/run.py` runs every test. For memory bugs, build with `./build.sh -g -fsanitize=address,undefined` and set `ASAN_OPTIONS=detect_leaks=0`, since stage 0 never frees memory.
- Files are joined in the order listed in `build.sh`, and all functions share one namespace. `tests/run.py` has the same lists.
- Every error needs a test: add a line marked `#!` to a `tests/reject_*.para` file, or to a `tests/reject_*.proof` file for the proof checker. Unmarked lines must not produce errors.
- A change to the proof checker's rules needs proofs it must accept in `tests/accept_*.proof` and, more importantly, ones it must reject. Make the same change to the second checker in `tests/oracle.py`, working from the rules and not from the code in `kernel/`, and plant a bug for it in `tests/mutants.py`.
- Contracts aren't proved yet. Say so wherever it could be missed.
- Never treat a timeout, a crash or unexpected output as a successful proof.
- This repository is public. Keep personal details, local paths and machine names out of it.
