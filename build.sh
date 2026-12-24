#!/bin/sh
set -e
cd "$(dirname "$0")"
mkdir -p build
(cd stage0 && cargo build --release --quiet)

program() {
    name=$1
    shift
    stage0/target/release/stage0 "$@" > "build/$name.c"
    clang -O2 -w -pthread $FLAGS "build/$name.c" -o "build/$name"
}
FLAGS="$*"

program paradise compiler/lexer.para compiler/ast.para compiler/parser.para compiler/types.para \
    compiler/checker.para compiler/main.para
program kernel kernel/term.para kernel/eval.para kernel/show.para kernel/check.para \
    kernel/inductive.para kernel/syntax.para kernel/main.para

program second tests/second/tree.para tests/second/check.para tests/second/main.para
program fuzz tests/second/tree.para tests/tools/common.para tests/tools/fuzz.para
program mutants tests/tools/common.para tests/tools/mutants.para
program test tests/tools/common.para tests/tools/lint.para tests/tools/run.para
