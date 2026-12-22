//! Recursive-descent parser.
use crate::ast::*;
use crate::diag::{err, Diag, Res};
use crate::lexer::Tok;

pub struct Parser {
    toks: Vec<(Tok, Span)>,
    pos: usize,
    aliases: Vec<(String, Type)>,
}

#[derive(Default)]
struct Clauses {
    requires: Vec<Expr>,
    ensures: Vec<Expr>,
    decreases: Vec<Expr>,
    diverges: bool,
}

pub fn parse(toks: Vec<(Tok, Span)>) -> Res<Program> {
    let mut p = Parser { toks, pos: 0, aliases: vec![] };
    let mut prog = Program::default();
    while !p.at(&Tok::Eof) {
        p.item(&mut prog)?;
    }
    prog.aliases = p.aliases;
    Ok(prog)
}

fn join(a: Span, b: Span) -> Span {
    if a.line == b.line { Span { line: a.line, col: a.col, end: b.end.max(a.end) } } else { Span { end: 0, ..a } }
}

fn show(t: &Tok) -> String {
    match t {
        Tok::Name(n) => format!("`{}`", n),
        Tok::Kw(k) | Tok::Op(k) => format!("`{}`", k),
        Tok::Int(i) => format!("`{}`", i),
        Tok::Str(_) => "a string".into(),
        Tok::Newline => "the end of the line".into(),
        Tok::Indent => "an indented block".into(),
        Tok::Dedent => "the end of the block".into(),
        Tok::Eof => "the end of the file".into(),
    }
}

impl Parser {
    fn peek(&self) -> &Tok { &self.toks[self.pos].0 }
    fn peek2(&self) -> &Tok { &self.toks[(self.pos + 1).min(self.toks.len() - 1)].0 }
    fn span(&self) -> Span { self.toks[self.pos].1 }
    fn prev(&self) -> Span { self.toks[self.pos.saturating_sub(1)].1 }
    fn at(&self, t: &Tok) -> bool { self.peek() == t }
    fn at_op(&self, o: &str) -> bool { matches!(self.peek(), Tok::Op(x) if *x == o) }
    fn at_kw(&self, k: &str) -> bool { matches!(self.peek(), Tok::Kw(x) if *x == k) }
    fn next(&mut self) -> Tok {
        let t = self.toks[self.pos].0.clone();
        if self.pos + 1 < self.toks.len() { self.pos += 1 }
        t
    }
    fn op(&mut self, o: &str) -> bool { let r = self.at_op(o); if r { self.next(); } r }
    fn kw(&mut self, k: &str) -> bool { let r = self.at_kw(k); if r { self.next(); } r }
    fn expect_op(&mut self, o: &str) -> Res<()> {
        if self.op(o) { Ok(()) } else { err(self.span(), format!("expected `{}`, found {}", o, show(self.peek()))) }
    }
    fn expect_kw(&mut self, k: &str) -> Res<()> {
        if self.kw(k) { Ok(()) } else { err(self.span(), format!("expected `{}`, found {}", k, show(self.peek()))) }
    }
    fn name(&mut self) -> Res<(String, Span)> {
        let s = self.span();
        match self.next() {
            Tok::Name(n) => Ok((n, s)),
            t => err(s, format!("expected a name, found {}", show(&t))),
        }
    }
    fn newline(&mut self) -> Res<()> {
        if self.at(&Tok::Eof) { return Ok(()) }
        if self.at(&Tok::Newline) { self.next(); Ok(()) } else {
            err(self.span(), format!("expected the end of the line, found {}", show(self.peek())))
        }
    }

    fn item(&mut self, prog: &mut Program) -> Res<()> {
        let s = self.span();
        match self.peek().clone() {
            Tok::Kw("def") | Tok::Kw("spec") | Tok::Kw("lemma") => {
                let f = self.func(None)?;
                prog.funcs.push(f);
                Ok(())
            }
            Tok::Kw("class") => self.class(prog),
            Tok::Kw("enum") => {
                self.next();
                let (name, _) = self.name()?;
                self.expect_op(":")?;
                self.newline()?;
                if !self.at(&Tok::Indent) { return err(self.span(), "expected an indented block") }
                self.next();
                let mut variants = vec![];
                while !self.at(&Tok::Dedent) {
                    let (v, _) = self.name()?;
                    let mut fields = vec![];
                    if self.op("(") {
                        while !self.at_op(")") {
                            let (f, _) = self.name()?;
                            self.expect_op(":")?;
                            fields.push((f, self.ty()?));
                            if !self.op(",") { break }
                        }
                        self.expect_op(")")?;
                    }
                    self.newline()?;
                    variants.push((v, fields));
                }
                self.next();
                prog.enums.push(Enum { name, variants });
                Ok(())
            }
            Tok::Name(n) if n == "type" && matches!(self.peek2(), Tok::Name(_)) => {
                self.next();
                let (a, _) = self.name()?;
                self.expect_op("=")?;
                let t = self.ty()?;
                self.aliases.push((a, t));
                self.newline()
            }
            Tok::Name(n) => {
                self.next();
                if self.op(":") { self.ty()?; }
                self.expect_op("=")?;
                let e = self.expr()?;
                self.newline()?;
                prog.consts.push((n, e));
                Ok(())
            }
            Tok::Str(_) => { self.next(); self.newline() }
            t => err(s, format!("expected a function, class or constant, found {}", show(&t))),
        }
    }

    fn class(&mut self, prog: &mut Program) -> Res<()> {
        self.expect_kw("class")?;
        let (name, span) = self.name()?;
        self.expect_op(":")?;
        self.newline()?;
        if !self.at(&Tok::Indent) { return err(self.span(), "expected an indented block") }
        self.next();
        let mut st = Struct { name: name.clone(), span, fields: vec![], invariants: vec![] };
        while !self.at(&Tok::Dedent) {
            match self.peek().clone() {
                Tok::Name(f) => {
                    let s = self.span();
                    self.next();
                    self.expect_op(":")?;
                    let t = self.ty()?;
                    self.newline()?;
                    if st.fields.iter().any(|x| x.0 == f) { return err(s, format!("`{}` already has a field `{}`", name, f)) }
                    st.fields.push((f, t));
                }
                Tok::Kw("invariant") => { self.next(); st.invariants.push(self.expr()?); self.newline()? }
                Tok::Kw("pass") => { self.next(); self.newline()? }
                Tok::Str(_) => { self.next(); self.newline()? }
                Tok::Kw("def") | Tok::Kw("spec") | Tok::Kw("lemma") => {
                    let f = self.func(Some(&name))?;
                    prog.funcs.push(f);
                }
                t => return err(self.span(), format!("expected a field, `invariant` or method, found {}", show(&t))),
            }
        }
        self.next();
        prog.structs.push(st);
        Ok(())
    }

    fn func(&mut self, class: Option<&str>) -> Res<Func> {
        let kind = if self.kw("spec") { FuncKind::Spec } else if self.kw("lemma") { FuncKind::Lemma } else { FuncKind::Exec };
        self.expect_kw("def")?;
        let (name, span) = self.name()?;
        self.expect_op("(")?;
        let mut params: Vec<Param> = vec![];
        while !self.at_op(")") {
            let mutable = self.kw("mut");
            let (n, s) = self.name()?;
            let ty = match class {
                Some(c) if params.is_empty() && n == "self" && !self.at_op(":") => Type::Struct(c.to_string()),
                _ => { self.expect_op(":")?; self.ty()? }
            };
            if params.iter().any(|p| p.name == n) { return err(s, format!("there are two parameters called `{}`", n)) }
            params.push(Param { name: n, ty, mutable, span: s });
            if !self.op(",") { break }
        }
        self.expect_op(")")?;
        let ret = if self.op("->") { self.ty()? } else { Type::None };
        self.expect_op(":")?;
        let mut c = Clauses::default();
        let body = self.block(Some(&mut c))?;
        if let Some(cl) = class {
            if params.first().map_or(true, |p| p.name != "self") {
                return err(span, "a method's first parameter must be `self` or `mut self`");
            }
            return Ok(Func { name: format!("{}.{}", cl, name), ..mk(span, kind, params, ret, c, body) });
        }
        Ok(Func { name, ..mk(span, kind, params, ret, c, body) })
    }

    fn ty(&mut self) -> Res<Type> {
        if self.kw("None") { return Ok(Type::None) }
        let (n, s) = self.name()?;
        Ok(match n.as_str() {
            "int" | "i64" => INT,
            "bool" => Type::Bool,
            "str" => Type::Str,
            "float" => return err(s, "`float` isn't supported yet"),
            "list" => {
                self.expect_op("[")?;
                let t = self.ty()?;
                self.expect_op("]")?;
                Type::List(Box::new(t))
            }
            _ => match self.aliases.iter().find(|a| a.0 == n) { Some(a) => a.1.clone(), None => int_type(&n).unwrap_or(Type::Struct(n)) },
        })
    }

    /// An indented block. Leading contract clauses go to `clauses`, if the caller accepts them.
    fn block(&mut self, mut clauses: Option<&mut Clauses>) -> Res<Vec<Stmt>> {
        if !self.at(&Tok::Newline) {
            return self.simple_line(); // `if x: return y`
        }
        self.next();
        if !self.at(&Tok::Indent) { return err(self.span(), "expected an indented block") }
        self.next();
        let mut out = vec![];
        while !self.at(&Tok::Dedent) {
            if let (Some(c), Tok::Kw(k)) = (clauses.as_deref_mut(), self.peek().clone()) {
                let s = self.span();
                if ["requires", "ensures", "decreases", "diverges"].contains(&k) {
                    if !out.is_empty() { return err(s, format!("`{}` must come before the function's code", k)) }
                    self.next();
                    match k {
                        "requires" => c.requires.push(self.expr()?),
                        "ensures" => c.ensures.push(self.expr()?),
                        "decreases" => c.decreases = self.exprs()?,
                        _ => c.diverges = true,
                    }
                    self.newline()?;
                    continue;
                }
            }
            if let Tok::Str(_) = self.peek() {
                if self.peek2() == &Tok::Newline { self.next(); self.next(); continue }
            }
            self.stmt(&mut out)?;
        }
        self.next();
        Ok(out)
    }

    fn loop_block(&mut self) -> Res<(LoopSpec, Vec<Stmt>)> {
        let mut spec = LoopSpec::default();
        if !self.at(&Tok::Newline) { return Ok((spec, self.simple_line()?)) }
        // Peel the clauses off the front, then parse the rest as an ordinary block.
        if self.peek2() != &Tok::Indent { self.next(); return err(self.span(), "expected an indented block") }
        self.next();
        self.next();
        loop {
            if self.kw("invariant") { spec.invariants.push(self.expr()?) }
            else if self.kw("decreases") { spec.decreases = self.exprs()? }
            else if self.kw("diverges") { spec.diverges = true }
            else { break }
            self.newline()?;
        }
        let mut out = vec![];
        while !self.at(&Tok::Dedent) { self.stmt(&mut out)? }
        self.next();
        Ok((spec, out))
    }

    fn simple_line(&mut self) -> Res<Vec<Stmt>> {
        let mut v = vec![self.simple()?];
        while self.op(";") { v.push(self.simple()?) }
        self.newline()?;
        Ok(v)
    }

    fn stmt(&mut self, out: &mut Vec<Stmt>) -> Res<()> {
        let s = self.span();
        let kind = match self.peek() {
            Tok::Kw("if") => {
                self.next();
                let mut arms = vec![];
                let c = self.expr()?;
                self.expect_op(":")?;
                arms.push((c, self.block(None)?));
                let mut els = vec![];
                loop {
                    if self.kw("elif") {
                        let c = self.expr()?;
                        self.expect_op(":")?;
                        arms.push((c, self.block(None)?));
                    } else if self.kw("else") {
                        self.expect_op(":")?;
                        els = self.block(None)?;
                        break;
                    } else { break }
                }
                StmtKind::If(arms, els)
            }
            Tok::Kw("while") => {
                self.next();
                let cond = self.expr()?;
                self.expect_op(":")?;
                let (spec, body) = self.loop_block()?;
                StmtKind::While { cond, spec, body }
            }
            Tok::Kw("for") => self.for_stmt()?,
            Tok::Kw("match") => {
                self.next();
                let e = self.expr()?;
                self.expect_op(":")?;
                self.newline()?;
                if !self.at(&Tok::Indent) { return err(self.span(), "expected an indented block") }
                self.next();
                let mut cases = vec![];
                while !self.at(&Tok::Dedent) {
                    self.expect_kw("case")?;
                    let (v, _) = self.name()?;
                    let mut names = vec![];
                    if self.op("(") {
                        while !self.at_op(")") {
                            names.push(self.name()?.0);
                            if !self.op(",") { break }
                        }
                        self.expect_op(")")?;
                    }
                    self.expect_op(":")?;
                    let b = self.block(None)?;
                    cases.push((if v == "_" { None } else { Some((v, names)) }, b));
                }
                self.next();
                StmtKind::Match(e, cases)
            }
            _ => { out.extend(self.simple_line()?); return Ok(()) }
        };
        out.push(Stmt { kind, span: s });
        Ok(())
    }

    fn for_stmt(&mut self) -> Res<StmtKind> {
        self.expect_kw("for")?;
        let (first, _) = self.name()?;
        let second = if self.op(",") { Some(self.name()?.0) } else { None };
        self.expect_kw("in")?;
        let it = self.expr()?;
        self.expect_op(":")?;
        let (spec, body) = self.loop_block()?;
        match it.kind {
            ExprKind::Call(ref n, ref a) if n == "range" => {
                if second.is_some() { return err(it.span, "`range` yields one value") }
                let zero = Expr::new(ExprKind::Int(0), it.span);
                let (lo, hi, step) = match a.as_slice() {
                    [hi] => (zero, hi.clone(), 1),
                    [lo, hi] => (lo.clone(), hi.clone(), 1),
                    [lo, hi, st] => (lo.clone(), hi.clone(), match lit(st) {
                        Some(k) if k != 0 => k,
                        _ => return err(st.span, "the step must be a non-zero integer literal"),
                    }),
                    _ => return err(it.span, "`range` takes 1 to 3 arguments"),
                };
                Ok(StmtKind::For { var: first, lo, hi, step, spec, body })
            }
            ExprKind::Call(ref n, ref a) if n == "enumerate" && a.len() == 1 => match second {
                Some(v) => Ok(StmtKind::ForEach { index: Some(first), var: v, iter: a[0].clone(), spec, body }),
                None => err(it.span, "write `for i, x in enumerate(..)`"),
            },
            _ if second.is_none() => Ok(StmtKind::ForEach { index: None, var: first, iter: it, spec, body }),
            _ => err(it.span, "two loop variables need `enumerate(..)`"),
        }
    }

    fn simple(&mut self) -> Res<Stmt> {
        let s = self.span();
        let kind = match self.peek().clone() {
            Tok::Kw("return") => {
                self.next();
                let e = if self.at(&Tok::Newline) || self.at_op(";") { None } else { Some(self.expr()?) };
                StmtKind::Return(e)
            }
            Tok::Kw("break") => { self.next(); StmtKind::Break }
            Tok::Kw("continue") => { self.next(); StmtKind::Continue }
            Tok::Kw("pass") => { self.next(); StmtKind::Pass }
            Tok::Kw("assert") => { self.next(); StmtKind::Assert(self.expr()?) }
            Tok::Kw("assume") => { self.next(); StmtKind::Assume(self.expr()?) }
            Tok::Kw("ghost") => {
                self.next();
                let (n, sp) = self.name()?;
                self.expect_op("=")?;
                StmtKind::Assign { target: Expr::new(ExprKind::Var(n), sp), ann: None, value: self.expr()?, ghost: true }
            }
            Tok::Kw(k @ ("requires" | "ensures")) => return err(s, format!("`{}` belongs at the top of a function", k)),
            Tok::Kw(k @ ("invariant" | "decreases" | "diverges")) => {
                return err(s, format!("`{}` belongs at the top of a loop", k))
            }
            _ => {
                let e = self.expr()?;
                if self.op(":") {
                    let t = self.ty()?;
                    self.expect_op("=")?;
                    StmtKind::Assign { target: e, ann: Some(t), value: self.expr()?, ghost: false }
                } else if self.op("=") {
                    StmtKind::Assign { target: e, ann: None, value: self.expr()?, ghost: false }
                } else if self.at_op(",") {
                    let mut l = vec![e];
                    while self.op(",") { l.push(self.expr()?) }
                    self.expect_op("=")?;
                    let r = self.exprs()?;
                    if l.len() != r.len() { return err(s, "both sides need the same number of values") }
                    StmtKind::Multi(l, r)
                } else {
                    let aug = match self.peek() {
                        Tok::Op("+=") => Some(BinOp::Add), Tok::Op("-=") => Some(BinOp::Sub),
                        Tok::Op("*=") => Some(BinOp::Mul), Tok::Op("//=") => Some(BinOp::FloorDiv),
                        Tok::Op("%=") => Some(BinOp::Mod), Tok::Op("&=") => Some(BinOp::BitAnd),
                        Tok::Op("|=") => Some(BinOp::BitOr), Tok::Op("^=") => Some(BinOp::BitXor),
                        Tok::Op("<<=") => Some(BinOp::Shl), Tok::Op(">>=") => Some(BinOp::Shr),
                        _ => None,
                    };
                    match aug {
                        Some(o) => { self.next(); StmtKind::Aug(e, o, self.expr()?) }
                        None => StmtKind::Expr(e),
                    }
                }
            }
        };
        Ok(Stmt { kind, span: join(s, self.prev()) })
    }

    fn exprs(&mut self) -> Res<Vec<Expr>> {
        let mut v = vec![self.expr()?];
        while self.op(",") { v.push(self.expr()?) }
        Ok(v)
    }

    // Loosest to tightest: implies, if-else, or, and, not, comparison, |, ^, &, shift, +, *, unary, **.
    pub fn expr(&mut self) -> Res<Expr> {
        let a = self.cond()?;
        if self.kw("implies") {
            let b = self.expr()?; // right associative
            return Ok(logic(LogicOp::Implies, a, b));
        }
        Ok(a)
    }

    fn cond(&mut self) -> Res<Expr> {
        let a = self.or()?;
        if self.kw("if") {
            let c = self.or()?;
            self.expect_kw("else")?;
            let b = self.cond()?;
            let s = join(a.span, b.span);
            return Ok(Expr::new(ExprKind::Cond(Box::new(c), Box::new(a), Box::new(b)), s));
        }
        Ok(a)
    }

    fn or(&mut self) -> Res<Expr> {
        let mut a = self.and()?;
        while self.kw("or") { let b = self.and()?; a = logic(LogicOp::Or, a, b) }
        Ok(a)
    }

    fn and(&mut self) -> Res<Expr> {
        let mut a = self.not()?;
        while self.kw("and") { let b = self.not()?; a = logic(LogicOp::And, a, b) }
        Ok(a)
    }

    fn not(&mut self) -> Res<Expr> {
        let s = self.span();
        if self.kw("not") {
            let e = self.not()?;
            let sp = join(s, e.span);
            return Ok(Expr::new(ExprKind::Not(Box::new(e)), sp));
        }
        self.cmp()
    }

    fn cmp(&mut self) -> Res<Expr> {
        let a = self.bin(0)?;
        let mut rest = vec![];
        loop {
            let o = match self.peek() {
                Tok::Op("<") => CmpOp::Lt, Tok::Op("<=") => CmpOp::Le, Tok::Op(">") => CmpOp::Gt,
                Tok::Op(">=") => CmpOp::Ge, Tok::Op("==") => CmpOp::Eq, Tok::Op("!=") => CmpOp::Ne,
                Tok::Kw("in") => CmpOp::In,
                Tok::Kw("not") if self.peek2() == &Tok::Kw("in") => { self.next(); CmpOp::NotIn }
                _ => break,
            };
            self.next();
            rest.push((o, self.bin(0)?));
        }
        if rest.is_empty() { return Ok(a) }
        let s = join(a.span, rest.last().unwrap().1.span);
        Ok(Expr::new(ExprKind::Cmp(Box::new(a), rest), s))
    }

    fn bin(&mut self, level: usize) -> Res<Expr> {
        const LEVELS: &[&[(&str, BinOp)]] = &[
            &[("|", BinOp::BitOr)],
            &[("^", BinOp::BitXor)],
            &[("&", BinOp::BitAnd)],
            &[("<<", BinOp::Shl), (">>", BinOp::Shr)],
            &[("+", BinOp::Add), ("-", BinOp::Sub)],
            &[("*", BinOp::Mul), ("//", BinOp::FloorDiv), ("%", BinOp::Mod)],
        ];
        if level == LEVELS.len() { return self.unary() }
        let mut a = self.bin(level + 1)?;
        loop {
            if level == 5 && self.at_op("/") {
                return err(self.span(), "`/` would give a float, which isn't supported yet; use `//`");
            }
            match LEVELS[level].iter().find(|(o, _)| self.at_op(o)) {
                Some((_, o)) => {
                    self.next();
                    let b = self.bin(level + 1)?;
                    let s = join(a.span, b.span);
                    a = Expr::new(ExprKind::Bin(*o, Box::new(a), Box::new(b)), s);
                }
                None => return Ok(a),
            }
        }
    }

    fn unary(&mut self) -> Res<Expr> {
        let s = self.span();
        if self.op("-") {
            let e = self.unary()?;
            let sp = join(s, e.span);
            return Ok(match e.kind {
                ExprKind::Int(i) => Expr::new(ExprKind::Int(-i), sp),
                _ => Expr::new(ExprKind::Neg(Box::new(e)), sp),
            });
        }
        let a = self.postfix()?;
        if self.op("**") {
            let b = self.unary()?;
            let sp = join(a.span, b.span);
            return Ok(Expr::new(ExprKind::Bin(BinOp::Pow, Box::new(a), Box::new(b)), sp));
        }
        Ok(a)
    }

    fn postfix(&mut self) -> Res<Expr> {
        let mut e = self.atom()?;
        loop {
            if self.op(".") {
                let (n, _) = self.name()?;
                if self.op("(") {
                    let (args, _) = self.args()?;
                    let s = join(e.span, self.prev());
                    e = Expr::new(ExprKind::Method(Box::new(e), n, args), s);
                } else {
                    let s = join(e.span, self.prev());
                    e = Expr::new(ExprKind::Field(Box::new(e), n), s);
                }
            } else if self.op("[") {
                let lo = if self.at_op(":") { None } else { Some(Box::new(self.expr()?)) };
                let kind = if self.op(":") {
                    let hi = if self.at_op("]") { None } else { Some(Box::new(self.expr()?)) };
                    ExprKind::Slice(Box::new(e.clone()), lo, hi)
                } else {
                    let mut i = lo.unwrap();
                    if let ExprKind::Int(k) = i.kind {
                        if k < 0 {
                            // xs[-1] means xs[len(xs) - 1]
                            let sp = i.span;
                            let len = Expr::new(ExprKind::Builtin(Builtin::Len, vec![e.clone()]), sp);
                            let kx = Expr::new(ExprKind::Int(-k), sp);
                            i = Box::new(Expr::new(ExprKind::Bin(BinOp::Sub, Box::new(len), Box::new(kx)), sp));
                        }
                    }
                    ExprKind::Index(Box::new(e.clone()), i)
                };
                self.expect_op("]")?;
                e = Expr::new(kind, join(e.span, self.prev()));
            } else if self.at_op("(") {
                return err(self.span(), "only named functions can be called");
            } else {
                return Ok(e);
            }
        }
    }

    /// Arguments after `(`, plus an optional `end="..."`.
    fn args(&mut self) -> Res<(Vec<Expr>, Option<Vec<u8>>)> {
        let mut v = vec![];
        let mut end = None;
        while !self.at_op(")") {
            if matches!(self.peek(), Tok::Name(n) if n == "end") && self.peek2() == &Tok::Op("=") {
                self.next();
                self.next();
                let s = self.span();
                match self.next() { Tok::Str(b) => end = Some(b), _ => return err(s, "`end` must be a string literal") }
            } else {
                v.push(self.expr()?);
            }
            if !self.op(",") { break }
        }
        self.expect_op(")")?;
        Ok((v, end))
    }

    fn atom(&mut self) -> Res<Expr> {
        let s = self.span();
        let kind = match self.next() {
            Tok::Int(i) => ExprKind::Int(i),
            Tok::Str(b) => ExprKind::Str(b),
            Tok::Kw("True") => ExprKind::Bool(true),
            Tok::Kw("False") => ExprKind::Bool(false),
            Tok::Op("(") => {
                let mut e = self.expr()?;
                self.expect_op(")")?;
                e.span = join(s, self.prev());
                return Ok(e);
            }
            Tok::Op("[") => {
                let mut v = vec![];
                while !self.at_op("]") {
                    v.push(self.expr()?);
                    if !self.op(",") { break }
                }
                self.expect_op("]")?;
                ExprKind::List(v)
            }
            Tok::Name(n) => {
                if !self.op("(") { ExprKind::Var(n) } else if n == "all" || n == "any" {
                    let body = self.expr()?;
                    return self.quant(n == "all", body, s);
                } else {
                    let (args, end) = self.args()?;
                    if end.is_some() && n != "print" { return err(s, "only `print` takes `end`") }
                    if n == "print" {
                        ExprKind::Builtin(Builtin::Print { end: end.unwrap_or(b"\n".to_vec()) }, args)
                    } else { ExprKind::Call(n, args) }
                }
            }
            t => return err(s, format!("expected an expression, found {}", show(&t))),
        };
        Ok(Expr::new(kind, join(s, self.prev())))
    }

    /// `all(body for v in dom if cond for ..)`, after the body.
    fn quant(&mut self, all: bool, body: Expr, start: Span) -> Res<Expr> {
        self.expect_kw("for").map_err(|d| Diag::new(d.span, "expected `for`, as in `all(xs[i] > 0 for i in range(n))`"))?;
        let (var, _) = self.name()?;
        self.expect_kw("in")?;
        let it = self.or()?;
        let dom = match it.kind {
            ExprKind::Call(ref n, ref a) if n == "range" => match a.as_slice() {
                [hi] => Domain::Range(Box::new(Expr::new(ExprKind::Int(0), it.span)), Box::new(hi.clone())),
                [lo, hi] => Domain::Range(Box::new(lo.clone()), Box::new(hi.clone())),
                _ => return err(it.span, "`range` takes 1 or 2 arguments here"),
            },
            _ => Domain::Each(Box::new(it)),
        };
        let cond = if self.kw("if") { Some(self.or()?) } else { None };
        let mut inner = if self.at_kw("for") { self.quant(all, body, start)? } else {
            self.expect_op(")")?;
            body
        };
        if let Some(c) = cond { inner = logic(if all { LogicOp::Implies } else { LogicOp::And }, c, inner) }
        let s = join(start, self.prev());
        Ok(Expr::new(ExprKind::Quant { all, var, dom, body: Box::new(inner) }, s))
    }
}

fn mk(span: Span, kind: FuncKind, params: Vec<Param>, ret: Type, c: Clauses, body: Vec<Stmt>) -> Func {
    Func {
        name: String::new(), span, kind, params, ret, body, locals: vec![],
        requires: c.requires, ensures: c.ensures, decreases: c.decreases, diverges: c.diverges,
    }
}

fn logic(o: LogicOp, a: Expr, b: Expr) -> Expr {
    let s = join(a.span, b.span);
    Expr::new(ExprKind::Logic(o, Box::new(a), Box::new(b)), s)
}

fn lit(e: &Expr) -> Option<i128> {
    if let ExprKind::Int(i) = e.kind { Some(i) } else { None }
}

pub fn int_type(n: &str) -> Option<Type> {
    let (signed, b) = if let Some(b) = n.strip_prefix('i') { (true, b) } else { (false, n.strip_prefix('u')?) };
    match b { "8" | "16" | "32" | "64" => Some(Type::Int { bits: b.parse().unwrap(), signed }), _ => None }
}
