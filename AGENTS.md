# Working on Paradise

Read `docs/design.md` first. Its table of settled decisions is the project owner's; don't reopen them.

- Write new parts of the compiler in Paradise, under `compiler/`. Change `stage0/` (Rust) only to support a feature the compiler needs.
- `./build.sh` builds the compiler with stage 0, and `python3 tests/run.py` runs every test. For memory bugs, build with `./build.sh -g -fsanitize=address,undefined` and set `ASAN_OPTIONS=detect_leaks=0`, since stage 0 never frees memory.
- Files are joined in the order listed in `build.sh`, and all functions share one namespace. `tests/run.py` has the same list.
- Every error needs a test: add a line marked `#!` to a `tests/reject_*.para` file. Unmarked lines must not produce errors.
- Contracts aren't proved yet. Say so wherever it could be missed.
- Never treat a timeout, a crash or unexpected output as a successful proof.
- This repository is public. Keep personal details, local paths and machine names out of it.
