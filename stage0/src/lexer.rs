//! Tokens, with Python's indentation rules.
use crate::ast::Span;
use crate::diag::{err, Res};

#[derive(Clone, PartialEq, Debug)]
pub enum Tok {
    Name(String),
    Kw(&'static str),
    Int(i128),
    Str(Vec<u8>),
    Op(&'static str),
    Newline,
    Indent,
    Dedent,
    Eof,
}

const KEYWORDS: &[&str] = &[
    "def", "class", "return", "if", "elif", "else", "while", "for", "in", "not", "and", "or", "True", "False",
    "None", "break", "continue", "pass", "assert", "is", "lambda", "import", "from", "try", "except", "raise",
    "with", "yield", "global", "del", "async", "await", "nonlocal", "finally", "as",
    // Paradise's own
    "requires", "ensures", "invariant", "decreases", "diverges", "assume", "implies", "ghost", "spec", "lemma", "mut",
    "enum", "match", "case",
];

const OPS: &[&str] = &[
    "**=", "//=", "<<=", ">>=", "->", "**", "//", "<<", ">>", "<=", ">=", "==", "!=", "+=", "-=", "*=", "%=", "&=",
    "|=", "^=", "/=", "+", "-", "*", "/", "%", "&", "|", "^", "~", "<", ">", "=", "(", ")", "[", "]", "{", "}", ",",
    ":", ".", ";", "@",
];

pub fn lex(src: &str) -> Res<Vec<(Tok, Span)>> {
    let mut out: Vec<(Tok, Span)> = vec![];
    let mut indents = vec![0usize];
    let mut depth = 0usize;
    let mut joined = false;
    let mut lineno = 0;
    for line in src.lines() {
        lineno += 1;
        let s: Vec<char> = line.chars().collect();
        let sp = |a: usize, b: usize| Span { line: lineno, col: a as u32 + 1, end: b as u32 + 1 };
        let mut i = 0;
        if depth == 0 && !joined {
            while i < s.len() && s[i] == ' ' { i += 1 }
            if i < s.len() && s[i] == '\t' {
                return err(sp(i, i + 1), "indent with spaces, not tabs");
            }
            if i == s.len() || s[i] == '#' { continue }
            if i > *indents.last().unwrap() {
                indents.push(i);
                out.push((Tok::Indent, sp(0, i)));
            }
            while i < *indents.last().unwrap() {
                indents.pop();
                out.push((Tok::Dedent, sp(i, i + 1)));
            }
            if i != *indents.last().unwrap() {
                return err(sp(i, i + 1), "this indentation doesn't match any enclosing block");
            }
        }
        joined = false;
        while i < s.len() {
            let c = s[i];
            let start = i;
            if c == ' ' || c == '\t' || c == '\r' { i += 1; continue }
            if c == '#' { break }
            if c == '\\' && s[i + 1..].iter().all(|c| c.is_whitespace()) { joined = true; break }
            if c.is_alphabetic() || c == '_' {
                while i < s.len() && (s[i].is_alphanumeric() || s[i] == '_') { i += 1 }
                let w: String = s[start..i].iter().collect();
                if !w.is_ascii() { return err(sp(start, i), "names must be ASCII") }
                let t = match KEYWORDS.iter().find(|k| **k == w) { Some(k) => Tok::Kw(k), None => Tok::Name(w) };
                out.push((t, sp(start, i)));
                continue;
            }
            if c.is_ascii_digit() {
                while i < s.len() && (s[i].is_ascii_alphanumeric() || s[i] == '_') { i += 1 }
                let w: String = s[start..i].iter().filter(|c| **c != '_').collect();
                let (digits, radix) = match w.get(..2) {
                    Some("0x") => (&w[2..], 16),
                    Some("0b") => (&w[2..], 2),
                    Some("0o") => (&w[2..], 8),
                    _ => (&w[..], 10),
                };
                match i128::from_str_radix(digits, radix) {
                    Ok(v) if v <= u64::MAX as i128 => out.push((Tok::Int(v), sp(start, i))),
                    _ => return err(sp(start, i), "not a valid integer literal (at most 64 bits)"),
                }
                if i + 1 < s.len() && s[i] == '.' && s[i + 1].is_ascii_digit() {
                    return err(sp(start, i + 2), "floating point isn't supported yet");
                }
                continue;
            }
            if c == '"' || c == '\'' {
                if s[i..].starts_with(&[c, c, c]) {
                    // Only single-line docstrings; longer prose belongs in comments.
                    let rest = &s[i + 3..];
                    match rest.windows(3).position(|w| w == [c, c, c]) {
                        Some(n) => {
                            i += 6 + n;
                            let text: String = rest[..n].iter().collect();
                            out.push((Tok::Str(text.into_bytes()), sp(start, i)));
                            continue;
                        }
                        None => return err(sp(start, s.len()), "triple-quoted strings must close on the same line; use `#` for longer comments"),
                    }
                }
                i += 1;
                let mut b = vec![];
                loop {
                    if i >= s.len() { return err(sp(start, i), "this string is never closed") }
                    if s[i] == c { i += 1; break }
                    if s[i] == '\\' {
                        i += 1;
                        let e = s.get(i).copied().unwrap_or(' ');
                        b.push(match e {
                            'n' => b'\n', 't' => b'\t', 'r' => b'\r', '0' => 0, '\\' => b'\\', '\'' => b'\'', '"' => b'"',
                            _ => return err(sp(i - 1, i + 1), "unknown escape"),
                        });
                        i += 1;
                    } else {
                        b.extend(s[i].to_string().bytes());
                        i += 1;
                    }
                }
                out.push((Tok::Str(b), sp(start, i)));
                continue;
            }
            let op = OPS.iter().find(|o| s[i..].iter().take(o.len()).copied().eq(o.chars()));
            match op {
                Some(o) => {
                    i += o.len();
                    match *o {
                        "(" | "[" | "{" => depth += 1,
                        ")" | "]" | "}" => depth = depth.saturating_sub(1),
                        _ => {}
                    }
                    out.push((Tok::Op(o), sp(start, i)));
                }
                None => return err(sp(i, i + 1), format!("unexpected character `{}`", c)),
            }
        }
        if depth == 0 && !joined && !matches!(out.last(), Some((Tok::Newline, _)) | None) {
            out.push((Tok::Newline, sp(s.len(), s.len() + 1)));
        }
    }
    let end = Span { line: lineno.max(1), col: 1, end: 2 };
    if depth > 0 { return err(end, "a bracket is never closed") }
    for _ in 1..indents.len() { out.push((Tok::Dedent, end)) }
    out.push((Tok::Eof, end));
    Ok(out)
}
