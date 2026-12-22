//! Bootstrap compiler: FILE.para... to C on stdout. It checks no contracts, so it must only ever
//! build the Paradise-written compiler. It goes away once that compiler can build itself.
#![allow(dead_code)]
mod ast;
mod cgen;
mod diag;
mod lexer;
mod parser;

fn main() {
    let paths: Vec<String> = std::env::args().skip(1).collect();
    if paths.is_empty() {
        eprintln!("usage: stage0 FILE.para... > out.c");
        std::process::exit(2);
    }
    // All files form one program. Joining them keeps this simple, at the cost of line numbers.
    let mut src = String::new();
    for p in &paths {
        src += &std::fs::read_to_string(p).unwrap_or_else(|e| {
            eprintln!("stage0: can't read {}: {}", p, e);
            std::process::exit(2);
        });
        src += "\n";
    }
    if std::env::var_os("STAGE0_TOKENS").is_some() {
        // For comparing against the Paradise lexer.
        for (t, s) in lexer::lex(&src).unwrap_or_default() {
            use lexer::Tok::*;
            let k = match t { Eof => 0, Newline => 1, Indent => 2, Dedent => 3, Name(_) | Kw(_) => 4, Int(_) => 5, Str(_) => 6, Op(_) => 7 };
            if k >= 4 { println!("{} {} {} {}", k, s.line, s.col, s.end) } else { println!("{}", k) }
        }
        return;
    }
    let r = lexer::lex(&src).and_then(parser::parse).and_then(|p| cgen::generate(&p, include_str!("../../runtime/runtime.c")));
    match r {
        Ok(c) => print!("{}", c),
        Err(d) => {
            eprint!("{}", diag::render(&paths.join("+"), &src, &d, false));
            std::process::exit(1);
        }
    }
}
