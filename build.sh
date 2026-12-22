#!/bin/sh
# Builds the Paradise compiler and the proof checker with stage 0. Pass extra clang flags as arguments.
set -e
cd "$(dirname "$0")"
mkdir -p build
(cd stage0 && cargo build --release --quiet)
stage0/target/release/stage0 compiler/lexer.para compiler/ast.para compiler/parser.para compiler/types.para \
    compiler/checker.para compiler/main.para > build/paradise.c
clang -O2 -w "$@" build/paradise.c -o build/paradise
# The proof checker is a program of its own, so that it can't come to depend on the compiler.
stage0/target/release/stage0 kernel/term.para kernel/eval.para kernel/show.para kernel/check.para \
    kernel/inductive.para kernel/syntax.para kernel/main.para > build/kernel.c
clang -O2 -w "$@" build/kernel.c -o build/kernel
