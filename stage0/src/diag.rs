//! Error messages with source excerpts.
use crate::ast::Span;

#[derive(Clone, Debug)]
pub struct Diag {
    pub span: Span,
    pub msg: String,
    pub notes: Vec<(Option<Span>, String)>,
}

pub type Res<T> = Result<T, Diag>;

impl Diag {
    pub fn new(span: Span, msg: impl Into<String>) -> Diag {
        Diag { span, msg: msg.into(), notes: vec![] }
    }
    pub fn note(mut self, n: impl Into<String>) -> Diag {
        self.notes.push((None, n.into()));
        self
    }
    pub fn at(mut self, s: Span, n: impl Into<String>) -> Diag {
        self.notes.push((Some(s), n.into()));
        self
    }
}

pub fn err<T>(span: Span, msg: impl Into<String>) -> Res<T> {
    Err(Diag::new(span, msg))
}

pub fn render(file: &str, src: &str, d: &Diag, color: bool) -> String {
    let c = |code: &str, s: &str| if color { format!("\x1b[{}m{}\x1b[0m", code, s) } else { s.to_string() };
    let excerpt = |s: Span, mark: &str, code: &str| {
        let line = src.lines().nth(s.line.saturating_sub(1) as usize).unwrap_or("");
        let n = s.line.to_string();
        let pad = " ".repeat(n.len());
        let start = s.col.saturating_sub(1) as usize;
        let len = line.chars().count();
        let end = if s.end > s.col { (s.end - 1) as usize } else { len };
        let width = end.min(len.max(start + 1)).saturating_sub(start).max(1);
        format!(
            "{} {}\n{} {} {}\n{} {} {}{}\n",
            pad, c("34", "|"), c("34", &n), c("34", "|"), line, pad, c("34", "|"),
            " ".repeat(start), c(code, &mark.repeat(width))
        )
    };
    let mut out = format!("{}: {}\n", c("1;31", "error"), c("1", &d.msg));
    out += &format!("  {} {}:{}:{}\n", c("34", "-->"), file, d.span.line, d.span.col);
    out += &excerpt(d.span, "^", "1;31");
    for (s, n) in &d.notes {
        match s {
            Some(s) => {
                out += &format!("  {} {} ({}:{})\n", c("34", "="), n, file, s.line);
                out += &excerpt(*s, "-", "34");
            }
            None => {
                for (i, l) in n.lines().enumerate() {
                    out += &format!("  {} {}\n", c("34", if i == 0 { "=" } else { " " }), l);
                }
            }
        }
    }
    out
}
