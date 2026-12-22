#!/bin/sh
# Builds the Paradise compiler with stage 0. Pass extra clang flags as arguments.
set -e
cd "$(dirname "$0")"
mkdir -p build
(cd stage0 && cargo build --release --quiet)
stage0/target/release/stage0 compiler/lexer.para compiler/ast.para compiler/parser.para compiler/types.para \
    compiler/checker.para compiler/main.para > build/paradise.c
clang -O2 -w "$@" build/paradise.c -o build/paradise
