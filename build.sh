#!/bin/sh
# Builds the Paradise compiler, the proof checker and the test tools with stage 0.
# Pass extra clang flags as arguments. `build/test` then runs every test.
set -e
cd "$(dirname "$0")"
mkdir -p build
(cd stage0 && cargo build --release --quiet)

# program NAME FILE...: joins the files, in this order, into the program build/NAME.
program() {
    name=$1
    shift
    stage0/target/release/stage0 "$@" > "build/$name.c"
    clang -O2 -w $FLAGS "build/$name.c" -o "build/$name"
}
FLAGS="$*"

program paradise compiler/lexer.para compiler/ast.para compiler/parser.para compiler/types.para \
    compiler/checker.para compiler/main.para
# The proof checker is a program of its own, so that it can't come to depend on the compiler.
program kernel kernel/term.para kernel/eval.para kernel/show.para kernel/check.para \
    kernel/inductive.para kernel/syntax.para kernel/main.para

# The test tools: a second proof checker to compare with, the fuzzer that compares them, the tool that
# plants bugs in the proof checker, and the program that runs every test.
program second tests/second/tree.para tests/second/check.para tests/second/main.para
program fuzz tests/second/tree.para tests/tools/common.para tests/tools/fuzz.para
program mutants tests/tools/common.para tests/tools/mutants.para
program test tests/tools/common.para tests/tools/run.para
