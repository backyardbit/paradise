# Working on Paradise

Read `docs/design.md` first. Its table of settled decisions is the project owner's; don't reopen them.

- Write new parts of the compiler in Paradise, under `compiler/`. Change `stage0/` (Rust) only to support a feature the compiler needs.
- The proof checker is in `kernel/` and builds as its own program. It must not use anything from `compiler/`. `docs/proof-checker.md` has its rules.
- `./build.sh` builds the compiler and the proof checker with stage 0, and `python3 tests/run.py` runs every test. For memory bugs, build with `./build.sh -g -fsanitize=address,undefined` and set `ASAN_OPTIONS=detect_leaks=0`, since stage 0 never frees memory.
- Files are joined in the order listed in `build.sh`, and all functions share one namespace. `tests/run.py` has the same lists.
- Every error needs a test: add a line marked `#!` to a `tests/reject_*.para` file, or to a `tests/reject_*.proof` file for the proof checker. Unmarked lines must not produce errors.
- A change to the proof checker's rules needs proofs it must accept in `tests/accept_*.proof` and, more importantly, ones it must reject. Make the same change to the second checker in `tests/oracle.py`, working from the rules and not from the code in `kernel/`, and plant a bug for it in `tests/mutants.py`.
- Contracts aren't proved yet. Say so wherever it could be missed.
- Never treat a timeout, a crash or unexpected output as a successful proof.
- This repository is public. Keep personal details, local paths and machine names out of it.
