//! Emits C straight from the syntax tree, inferring types on the way.
//! Contracts and ghost code are erased unchecked, and memory is never freed.
use crate::ast::*;
use crate::diag::{err, Res};
use std::collections::HashMap;

type Env = HashMap<String, (Type, bool)>; // type, and whether the C variable is a pointer

pub struct Gen<'a> {
    p: &'a Program,
    vars: Env,
    ret: Type,
    out: String,
    tmp: usize,
    lists: Vec<Type>,
    decls: Vec<(String, Type)>,
}

fn same(t: &Type, a: String, b: String) -> String {
    match t {
        Type::List(_) | Type::Struct(_) | Type::Str => format!("eq_{}({}, {})", mangle(t), a, b),
        _ => format!("{} == {}", a, b),
    }
}

pub fn generate(p: &Program, runtime: &str) -> Res<String> {
    let mut g = Gen { p, vars: HashMap::new(), ret: Type::None, out: String::new(), tmp: 0, lists: vec![], decls: vec![] };
    for s in &p.structs { for (_, t) in &s.fields { g.ctype(t); } }
    for e in &p.enums { for (_, t) in e.variants.iter().flat_map(|v| &v.1) { g.ctype(t); } }
    let mut protos = String::new();
    let mut bodies = String::new();
    for f in p.funcs.iter().filter(|f| f.kind == FuncKind::Exec) {
        let (proto, body) = g.func(f)?;
        protos += &format!("{};\n", proto);
        bodies += &format!("{} {{\n{}}}\n", proto, body);
    }
    let main = match p.funcs.iter().find(|f| f.name == "main") { Some(f) => f, None => return err(Span { line: 1, col: 1, end: 2 }, "there is no `main`") };
    let mut o = format!("{}\n", runtime);
    for s in &p.structs { o += &format!("typedef struct S_{0} S_{0};\n", s.name) }
    for e in &p.enums { o += &format!("typedef struct E_{0} *S_{0};\n", e.name) }
    let lists = g.lists.clone();
    let user: Vec<&Type> = lists.iter().filter(|t| !["L_u8", "L_L_u8"].contains(&mangle(t).as_str())).collect();
    let mut user: Vec<&Type> = user;
    let mut seen = vec![];
    user.retain(|t| { let m = mangle(t); let new = !seen.contains(&m); seen.push(m); new });
    for t in &user { o += &format!("typedef struct {0} {0};\n", mangle(t)) }
    for t in &user { o += &format!("PD_LIST({}, {})\n", mangle(&t.elem().unwrap()), mangle(t)) }
    let mut done = vec![];
    for s in &p.structs { struct_def(p, s, &mut done, &mut o) }
    for e in &p.enums {
        let fields: String = e.variants.iter().enumerate().flat_map(|(k, v)| v.1.iter().map(move |(f, t)| format!(" {} f{}_{};", mangle(t), k, f))).collect();
        o += &format!("struct E_{} {{ int tag;{} }};\n", e.name, fields);
    }
    // Deep copies, so that nested lists keep value semantics.
    // `str` and `list[u8]` share a C type, so keep one helper per C name, preferring the deep copy.
    let mut all: Vec<Type> = lists.iter().cloned().chain(p.structs.iter().map(|s| Type::Struct(s.name.clone()))).collect();
    all.sort_by_key(|t| (mangle(t), t.elem().map_or(false, |e| p.is_copy(&e))));
    all.dedup_by_key(|t| mangle(t));
    for t in &all { o += &format!("static {0} copy_{0}({0} a);\n", mangle(t)) }
    for t in &all {
        let m = mangle(t);
        o += &match t {
            Type::Struct(n) => format!("static {0} copy_{0}({0} a) {{ {1}return a; }}\n", m, p.strukt(n).fields.iter()
                .filter(|(_, t)| !p.is_copy(t)).map(|(f, t)| format!("a.f_{0} = copy_{1}(a.f_{0}); ", f, mangle(t))).collect::<String>()),
            _ => {
                let e = t.elem().unwrap();
                let step = if p.is_copy(&e) { "r.d[i] = a.d[i];".into() } else { format!("r.d[i] = copy_{}(a.d[i]);", mangle(&e)) };
                format!("static {0} copy_{0}({0} a) {{ {0} r = {{pd_alloc(a.n, sizeof *a.d), a.n, a.n}}; for (int64_t i = 0; i < a.n; i++) {1} return r; }}\n", m, step)
            }
        };
    }
    // Structural equality.
    let eq: Vec<Type> = all.iter().cloned().chain(p.enums.iter().map(|e| Type::Struct(e.name.clone()))).collect();
    for t in &eq { o += &format!("static bool eq_{0}({0} a, {0} b);\n", mangle(t)) }
    for t in &eq {
        let body = match t {
            Type::Struct(n) => match p.enumeration(n) {
                Some(e) => {
                    let cases: String = e.variants.iter().enumerate().map(|(k, v)| format!("case {}: return true{}; ", k,
                        v.1.iter().map(|(f, t)| format!(" && {}", same(t, format!("a->f{}_{}", k, f), format!("b->f{}_{}", k, f)))).collect::<String>())).collect();
                    format!("if (a == b) return true; if (a->tag != b->tag) return false; switch (a->tag) {{ {}}} return true;", cases)
                }
                None => format!("return true{};", p.strukt(n).fields.iter().map(|(f, t)| format!(" && {}", same(t, format!("a.f_{}", f), format!("b.f_{}", f)))).collect::<String>()),
            },
            _ => format!("if (a.n != b.n) return false; for (int64_t i = 0; i < a.n; i++) if (!({})) return false; return true;", same(&t.elem().unwrap(), "a.d[i]".into(), "b.d[i]".into())),
        };
        o += &format!("static bool eq_{0}({0} a, {0} b) {{ {1} }}\n", mangle(t), body);
    }
    o += &protos;
    o += &bodies;
    let call = if main.ret == Type::None { "f_main(); return 0;" } else { "return (int)f_main();" };
    o += &format!("static int pd_run_main(void) {{ {} }}\n", call);
    o += "int main(int c, char **v) { pd_argc = c; pd_argv = v; int r = pd_start(); pd_flush(); return r; }\n";
    Ok(o)
}

fn struct_def(p: &Program, s: &Struct, done: &mut Vec<String>, o: &mut String) {
    if done.contains(&s.name) { return }
    done.push(s.name.clone());
    for (_, t) in &s.fields { if let Type::Struct(n) = t { if p.enumeration(n).is_none() { struct_def(p, p.strukt(n), done, o) } } }
    let fields: String = s.fields.iter().map(|(n, t)| format!("{} f_{}; ", mangle(t), n)).collect();
    *o += &format!("struct S_{} {{ {}}};\n", s.name, fields);
}

fn mangle(t: &Type) -> String {
    match t {
        Type::Bool => "bool".into(),
        Type::Int { bits, signed } => format!("{}int{}_t", if *signed { "" } else { "u" }, bits),
        Type::Str => "L_u8".into(),
        Type::List(t) => match &**t {
            Type::Int { bits, signed } => format!("L_{}{}", if *signed { "i" } else { "u" }, bits),
            t => format!("L_{}", mangle(t)),
        },
        Type::Struct(n) => format!("S_{}", n),
        Type::None => "void".into(),
        Type::Math | Type::Unknown => "int64_t".into(),
    }
}

fn cstr(b: &[u8]) -> String {
    b.iter().map(|c| match c { b'"' => "\\\"".into(), b'\\' => "\\\\".into(), 32..=126 if *c != b'?' => (*c as char).to_string(), _ => format!("\\{:03o}", c) }).collect()
}

fn binop(o: BinOp) -> &'static str {
    match o {
        BinOp::Add => "+", BinOp::Sub => "-", BinOp::Mul => "*", BinOp::BitAnd => "&", BinOp::BitOr => "|",
        BinOp::BitXor => "^", BinOp::Shl => "<<", BinOp::Shr => ">>", _ => unreachable!(),
    }
}

impl<'a> Gen<'a> {
    fn ctype(&mut self, t: &Type) -> String {
        if let Type::List(e) = t {
            self.ctype(e);
            if !self.lists.contains(t) { self.lists.push(t.clone()) }
        }
        if *t == Type::Str { self.ctype(&Type::List(Box::new(U8))); }
        mangle(t)
    }

    fn fresh(&mut self) -> String { self.tmp += 1; format!("t{}", self.tmp) }

    fn func(&mut self, f: &Func) -> Res<(String, String)> {
        self.vars.clear();
        self.decls.clear();
        self.out.clear();
        self.ret = f.ret.clone();
        let mut ps = vec![];
        for q in &f.params {
            ps.push(format!("{} {}v_{}", self.ctype(&q.ty), if q.mutable { "*" } else { "" }, q.name));
            self.vars.insert(q.name.clone(), (q.ty.clone(), q.mutable));
        }
        let ps = if ps.is_empty() { "void".into() } else { ps.join(", ") };
        let proto = format!("static {} f_{}({})", self.ctype(&f.ret), f.name.replace('.', "_"), ps);
        self.block(&f.body)?;
        let decls: String = self.decls.iter().map(|(n, t)| format!("{} v_{} = {{0}};\n", mangle(t), n)).collect();
        Ok((proto, decls + &self.out))
    }

    fn declare(&mut self, n: &str, t: &Type, s: Span) -> Res<()> {
        match self.vars.get(n) {
            Some((old, _)) if old == t => Ok(()),
            Some((old, _)) => err(s, format!("`{}` is already a `{}`, so it can't become a `{}`", n, old, t)),
            None => {
                self.ctype(t);
                self.vars.insert(n.into(), (t.clone(), false));
                self.decls.push((n.into(), t.clone()));
                Ok(())
            }
        }
    }

    fn block(&mut self, b: &[Stmt]) -> Res<()> { b.iter().try_for_each(|s| self.stmt(s)) }

    fn stmt(&mut self, s: &Stmt) -> Res<()> {
        match &s.kind {
            StmtKind::Pass | StmtKind::Assert(_) | StmtKind::Assume(_) | StmtKind::Assign { ghost: true, .. } => {}
            StmtKind::Assign { target, ann, value, .. } => {
                let want = match (&target.kind, ann) {
                    (_, Some(t)) => Some(t.clone()),
                    (ExprKind::Var(n), _) => self.vars.get(n).map(|v| v.0.clone()),
                    _ => Some(self.expr(target, None)?.1),
                };
                let (c, t) = self.expr(value, want.as_ref())?;
                let t = want.unwrap_or(t);
                if t == Type::Unknown { return err(value.span, "annotate this variable's type") }
                if let ExprKind::Var(n) = &target.kind { self.declare(n, &t, target.span)? }
                // The value is computed before the place, as in Python.
                let tmp = self.fresh();
                let place = self.expr(target, None)?.0;
                self.out += &format!("{{ {} {} = {}; {} = {}; }}\n", mangle(&t), tmp, c, place, tmp);
            }
            StmtKind::Multi(l, r) => {
                let mut pre = String::new();
                let mut post = String::new();
                for (a, b) in l.iter().zip(r) {
                    let want = match &a.kind {
                        ExprKind::Var(n) => self.vars.get(n).map(|v| v.0.clone()),
                        _ => Some(self.expr(a, None)?.1),
                    };
                    let (c, t) = self.expr(b, want.as_ref())?;
                    let t = want.unwrap_or(t);
                    if let ExprKind::Var(n) = &a.kind { self.declare(n, &t, a.span)? }
                    let tmp = self.fresh();
                    pre += &format!("{} {} = {}; ", mangle(&t), tmp, c);
                    post += &format!("{} = {}; ", self.expr(a, None)?.0, tmp);
                }
                self.out += &format!("{{ {}{}}}\n", pre, post);
            }
            StmtKind::Aug(t, o, v) => {
                let e = Expr::new(ExprKind::Bin(*o, Box::new(t.clone()), Box::new(v.clone())), s.span);
                let (place, ty) = self.expr(t, None)?;
                let c = self.expr(&e, Some(&ty))?.0;
                self.out += &format!("{} = {};\n", place, c);
            }
            StmtKind::If(arms, els) => {
                for (i, (c, b)) in arms.iter().enumerate() {
                    let c = self.expr(c, None)?.0;
                    self.out += &format!("{}if ({}) {{\n", if i > 0 { "} else " } else { "" }, c);
                    self.block(b)?;
                }
                self.out += "} else {\n";
                self.block(els)?;
                self.out += "}\n";
            }
            StmtKind::While { cond, body, .. } => {
                let c = self.expr(cond, None)?.0;
                self.out += &format!("while ({}) {{\n", c);
                self.block(body)?;
                self.out += "}\n";
            }
            StmtKind::For { var, lo, hi, step, body, .. } => {
                let (l, t) = self.expr(lo, None)?;
                let (h, t2) = self.expr(hi, None)?;
                let t = if let ExprKind::Int(_) = lo.kind { t2 } else { t };
                self.declare(var, &t, s.span)?;
                let (i, e) = (self.fresh(), self.fresh());
                self.out += &format!("for (int64_t {i} = {l}, {e} = {h}; {i} {} {e}; {i} += {step}) {{ v_{var} = {i};\n", if *step > 0 { "<" } else { ">" });
                self.block(body)?;
                self.out += "}\n";
            }
            StmtKind::ForEach { index, var, iter, body, .. } => {
                let (l, t) = self.expr(iter, None)?;
                let Some(e) = t.elem() else { return err(iter.span, format!("can't loop over a `{}`", t)) };
                self.declare(var, &e, s.span)?;
                let (xs, i) = (self.fresh(), self.fresh());
                let mut set = format!("v_{} = {}.d[{}];", var, xs, i);
                if let Some(n) = index { self.declare(n, &INT, s.span)?; set += &format!(" v_{} = {};", n, i) }
                self.out += &format!("{{ {} {xs} = {}; for (int64_t {i} = 0; {i} < {xs}.n; {i}++) {{ {}\n", mangle(&t), l, set);
                self.block(body)?;
                self.out += "} }\n";
            }
            StmtKind::Match(e, cases) => {
                let (c, t) = self.expr(e, None)?;
                let Some(en) = (if let Type::Struct(n) = &t { self.p.enumeration(n) } else { None }) else { return err(e.span, format!("can't match on a `{}`", t)) };
                let v = self.fresh();
                self.out += &format!("{{ {} {} = {};\n", mangle(&t), v, c);
                for (i, (pat, body)) in cases.iter().enumerate() {
                    if i > 0 { self.out += "else " }
                    let saved = self.vars.clone();
                    match pat {
                        None => self.out += "{\n",
                        Some((name, binds)) => {
                            let Some(k) = en.variants.iter().position(|x| x.0 == *name) else { return err(s.span, format!("`{}` has no variant `{}`", en.name, name)) };
                            if en.variants[k].1.len() != binds.len() { return err(s.span, format!("`{}` has {} fields", name, en.variants[k].1.len())) }
                            self.out += &format!("if ({}->tag == {}) {{\n", v, k);
                            for (b, (f, ft)) in binds.iter().zip(&en.variants[k].1) {
                                if b == "_" { continue }
                                self.vars.insert(b.clone(), (ft.clone(), false));
                                self.out += &format!("{} v_{} = {}->f{}_{};\n", mangle(ft), b, v, k, f);
                            }
                        }
                    }
                    self.block(body)?;
                    self.out += "}\n";
                    // Pattern variables end with their case, but other new variables belong to the function.
                    let bound: Vec<&String> = pat.iter().flat_map(|p| &p.1).collect();
                    for b in bound { match saved.get(b) { Some(x) => { self.vars.insert(b.clone(), x.clone()); } None => { self.vars.remove(b); } } }
                }
                self.out += "}\n";
            }
            StmtKind::Break => self.out += "break;\n",
            StmtKind::Continue => self.out += "continue;\n",
            StmtKind::Return(None) => self.out += "return;\n",
            StmtKind::Return(Some(e)) => {
                let r = self.ret.clone();
                let c = self.expr(e, Some(&r))?.0;
                self.out += &format!("return {};\n", c);
            }
            StmtKind::Expr(e) => {
                if let ExprKind::Call(n, _) = &e.kind {
                    if self.p.funcs.iter().any(|f| f.name == *n && f.kind == FuncKind::Lemma) { return Ok(()) }
                }
                let c = self.expr(e, None)?.0;
                self.out += &format!("{};\n", c);
            }
        }
        Ok(())
    }

    /// Two integer operands, with a literal taking the other side's type.
    fn pair(&mut self, a: &Expr, b: &Expr, want: Option<&Type>) -> Res<(String, String, Type)> {
        let literal = |e: &Expr| matches!(&e.kind, ExprKind::Int(_)) || matches!(&e.kind, ExprKind::Str(s) if s.len() == 1);
        if literal(a) && !literal(b) {
            let (y, t) = self.expr(b, want)?;
            let (x, _) = self.expr(a, Some(&t))?;
            return Ok((x, y, t));
        }
        let (x, t) = self.expr(a, want)?;
        let (y, u) = self.expr(b, Some(&t))?;
        let wider = match (t.range(), u.range()) { (Some(p), Some(q)) if q.0 < p.0 || q.1 > p.1 => u, _ => t };
        Ok((x, y, wider))
    }

    fn call(&mut self, name: &str, args: &[Expr], s: Span) -> Res<(String, Type)> {
        let Some(f) = self.p.funcs.iter().find(|f| f.name == name) else { return err(s, format!("there is no function `{}`", name)) };
        if f.kind != FuncKind::Exec { return err(s, format!("`{}` only exists in proofs, so running code can't call it", name)) }
        if f.params.len() != args.len() { return err(s, format!("`{}` takes {} arguments, not {}", name, f.params.len(), args.len())) }
        let mut cs = vec![];
        for (q, a) in f.params.iter().zip(args) {
            let c = self.expr(a, Some(&q.ty))?.0;
            cs.push(if q.mutable { format!("&{}", c) } else { c });
        }
        Ok((format!("f_{}({})", name.replace('.', "_"), cs.join(", ")), f.ret.clone()))
    }

    fn expr(&mut self, e: &Expr, want: Option<&Type>) -> Res<(String, Type)> {
        let (c, t) = self.expr_inner(e, want)?;
        if let Some(w) = want {
            let compatible = t == *w || (t.is_int() && w.is_int()) || (t == Type::Str && *w == Type::List(Box::new(U8)));
            if !compatible && *w != Type::Unknown && t != Type::Unknown {
                return err(e.span, format!("expected a `{}`, but this is a `{}`", w, t));
            }
        }
        Ok((c, t))
    }

    fn expr_inner(&mut self, e: &Expr, want: Option<&Type>) -> Res<(String, Type)> {
        let bytes = Type::List(Box::new(U8));
        Ok(match &e.kind {
            ExprKind::Int(i) => {
                let t = want.filter(|t| t.is_int()).cloned().unwrap_or(INT);
                let c = if *i > i64::MAX as i128 { format!("{}ull", i) } else if *i == i64::MIN as i128 { "INT64_MIN".into() } else { format!("(({}){})", mangle(&t), i) };
                (c, t)
            }
            ExprKind::Bool(b) => (b.to_string(), Type::Bool),
            ExprKind::Str(b) if b.len() == 1 && want.map_or(false, |t| t.is_int()) => (b[0].to_string(), U8),
            ExprKind::Str(b) => { self.ctype(&Type::Str); (format!("((L_u8){{(uint8_t *)\"{}\", {}, 0}})", cstr(b), b.len()), Type::Str) }
            ExprKind::Var(n) => match self.vars.get(n) {
                Some((t, true)) => (format!("(*v_{})", n), t.clone()),
                Some((t, false)) => (format!("v_{}", n), t.clone()),
                None => match self.p.consts.iter().find(|c| c.0 == *n) {
                    Some((_, v)) => self.expr(v, want)?,
                    None => return err(e.span, format!("there is no variable `{}`", n)),
                },
            },
            ExprKind::Neg(a) => { let (c, t) = self.expr(a, want)?; (format!("(-{})", c), t) }
            ExprKind::Not(a) => (format!("(!{})", self.expr(a, Some(&Type::Bool))?.0), Type::Bool),
            ExprKind::Bin(o, a, b) => {
                let (x, y, t) = self.pair(a, b, want)?;
                if let (BinOp::Add, Type::List(_)) = (o, &t) {
                    let (m, r, v) = (mangle(&t), self.fresh(), self.fresh());
                    return Ok((format!("({{ {m} {r} = copy_{m}({x}); {m} {v} = copy_{m}({y}); for (int64_t i = 0; i < {v}.n; i++) PD_PUSH(&{r}, {v}.d[i]); {r}; }})"), t));
                }
                if !t.is_int() { return err(e.span, format!("a `{}` has no such operator", t)) }
                let c = match o {
                    BinOp::FloorDiv => format!("pd_fdiv({}, {})", x, y),
                    BinOp::Mod => format!("pd_fmod({}, {})", x, y),
                    BinOp::Pow => match b.kind {
                        ExprKind::Int(k @ 1..=64) => vec![x; k as usize].join(" * "),
                        _ => return err(b.span, "the exponent must be a literal from 1 to 64"),
                    },
                    _ => format!("{} {} {}", x, binop(*o), y),
                };
                (format!("(({})({}))", mangle(&t), c), t)
            }
            ExprKind::Cmp(a, rest) => {
                let mut parts = vec![];
                let mut left: &Expr = a;
                for (o, r) in rest {
                    if let CmpOp::In | CmpOp::NotIn = o {
                        let (l, t) = self.expr(r, None)?;
                        let Some(et) = t.elem() else { return err(r.span, "`in` needs a list or string") };
                        let x = self.expr(left, Some(&et))?.0;
                        let (xs, v, f) = (self.fresh(), self.fresh(), self.fresh());
                        let equal = same(&et, format!("{xs}.d[i]"), v.clone());
                        let c = format!("({{ {} {xs} = {}; {} {v} = {}; bool {f} = false; for (int64_t i = 0; i < {xs}.n && !{f}; i++) {f} = {equal}; {f}; }})", mangle(&t), l, mangle(&et), x);
                        parts.push(if *o == CmpOp::In { c } else { format!("!{}", c) });
                    } else {
                        let (x, y, t) = self.pair(left, r, None)?;
                        parts.push(match o {
                            CmpOp::Eq => same(&t, x, y),
                            CmpOp::Ne => format!("!({})", same(&t, x, y)),
                            _ if t.elem().is_none() && !matches!(t, Type::Struct(_)) => {
                                let op = match o { CmpOp::Lt => "<", CmpOp::Le => "<=", CmpOp::Gt => ">", _ => ">=" };
                                format!("{} {} {}", x, op, y)
                            }
                            _ => return err(e.span, format!("stage 0 can't compare `{}`", t)),
                        });
                    }
                    left = r;
                }
                (format!("({})", parts.join(" && ")), Type::Bool)
            }
            ExprKind::Logic(o, a, b) => {
                let x = self.expr(a, Some(&Type::Bool))?.0;
                let y = self.expr(b, Some(&Type::Bool))?.0;
                (match o { LogicOp::And => format!("({} && {})", x, y), LogicOp::Or => format!("({} || {})", x, y), LogicOp::Implies => format!("(!{} || {})", x, y) }, Type::Bool)
            }
            ExprKind::Cond(c, a, b) => {
                let c = self.expr(c, Some(&Type::Bool))?.0;
                let (x, y, t) = self.pair(a, b, want)?;
                (format!("({} ? {} : {})", c, x, y), t)
            }
            ExprKind::Call(n, args) => return self.named(n, args, e.span, want),
            ExprKind::New(..) => unreachable!("the parser doesn't make these"),
            ExprKind::Method(r, n, args) if self.enum_named(r).is_some() => return self.variant(r, n, args, e.span),
            ExprKind::Field(r, n) if self.enum_named(r).is_some() => return self.variant(r, n, &[], e.span),
            ExprKind::Method(r, n, args) => {
                let (c, t) = self.expr(r, None)?;
                match (&t, n.as_str(), args.as_slice()) {
                    (Type::List(et), "append", [x]) => { let x = self.expr(x, Some(et))?.0; (format!("PD_PUSH(&{}, {})", c, x), Type::None) }
                    (Type::List(et), "pop", []) => { let p = self.fresh(); (format!("({{ {} *{p} = &{}; {p}->d[--{p}->n]; }})", mangle(&t), c), (**et).clone()) }
                    (Type::Str, "copy", []) => (format!("copy_L_u8({})", c), bytes),
                    (Type::Struct(s), "copy", []) if self.p.enumeration(s).is_some() => (c, t),
                    (Type::List(_) | Type::Struct(_), "copy", []) => (format!("copy_{}({})", mangle(&t), c), t),
                    (Type::Struct(s), ..) => {
                        let mut all = vec![(**r).clone()];
                        all.extend(args.iter().cloned());
                        self.call(&format!("{}.{}", s, n), &all, e.span)?
                    }
                    _ => return err(e.span, format!("a `{}` has no method `{}`", t, n)),
                }
            }
            ExprKind::Field(a, n) => {
                let (c, t) = self.expr(a, None)?;
                let Type::Struct(s) = &t else { return err(e.span, format!("a `{}` has no fields", t)) };
                if self.p.enumeration(s).is_some() { return err(e.span, "use `match` to look inside an enum") }
                match self.p.strukt(s).fields.iter().find(|f| f.0 == *n) {
                    Some((_, ft)) => (format!("{}.f_{}", c, n), ft.clone()),
                    None => return err(e.span, format!("`{}` has no field `{}`", s, n)),
                }
            }
            ExprKind::Index(a, i) => {
                let (c, t) = self.expr(a, None)?;
                let i = self.expr(i, Some(&INT))?.0;
                match t.elem() { Some(et) => (format!("{}.d[{}]", c, i), et), None => return err(e.span, format!("can't index a `{}`", t)) }
            }
            ExprKind::Slice(a, lo, hi) => {
                let (c, t) = self.expr(a, None)?;
                if t.elem().is_none() { return err(e.span, format!("can't slice a `{}`", t)) }
                let (x, l) = (self.fresh(), self.fresh());
                let lo = match lo { Some(b) => self.expr(b, Some(&INT))?.0, None => "0".into() };
                let hi = match hi { Some(b) => self.expr(b, Some(&INT))?.0, None => format!("{}.n", x) };
                let m = mangle(&t);
                (format!("({{ {m} {x} = {c}; int64_t {l} = {lo}; copy_{m}(({m}){{{x}.d + {l}, {hi} - {l}, 0}}); }})"), if t == Type::Str { bytes } else { t })
            }
            ExprKind::List(v) => {
                let et = want.and_then(|t| t.elem());
                if v.is_empty() {
                    let t = want.cloned().unwrap_or(Type::Unknown);
                    return Ok((format!("(({}){{0}})", self.ctype(&t)), t));
                }
                let (c0, t0) = self.expr(&v[0], et.as_ref())?;
                let t0 = et.unwrap_or(t0);
                let t = Type::List(Box::new(t0.clone()));
                let (m, r) = (self.ctype(&t), self.fresh());
                let mut c = format!("({{ {m} {r} = {{0}}; PD_PUSH(&{r}, {c0}); ");
                for x in &v[1..] { let x = self.expr(x, Some(&t0))?.0; c += &format!("PD_PUSH(&{r}, {x}); ") }
                (format!("{}{}; }})", c, r), t)
            }
            ExprKind::Repeat(..) => unreachable!("the parser doesn't make these"),
            ExprKind::Cast(..) => unreachable!("the parser doesn't make these"),
            ExprKind::Builtin(b, args) => match b {
                Builtin::Len => (format!("{}.n", self.expr(&args[0], None)?.0), INT),
                Builtin::Print { end } => {
                    let mut c = String::from("({ ");
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 { c += "pd_put((const uint8_t *)\" \", 1); " }
                        let (x, t) = self.expr(a, None)?;
                        c += &match t {
                            Type::Bool => format!("pd_put_bool({}); ", x),
                            Type::Int { bits: 64, signed: false } => format!("pd_put_uint({}, false); ", x),
                            Type::Int { .. } => format!("pd_put_int({}); ", x),
                            Type::Str => { let v = self.fresh(); format!("L_u8 {v} = {x}; pd_put({v}.d, {v}.n); ") }
                            t => return err(a.span, format!("stage 0 can't print a `{}`", t)),
                        };
                    }
                    (format!("{}pd_put((const uint8_t *)\"{}\", {}); }})", c, cstr(end), end.len()), Type::None)
                }
                _ => return err(e.span, "this only exists in proofs"),
            },
            ExprKind::Quant { all, var, dom, body } => {
                let (i, r) = (self.fresh(), self.fresh());
                let saved = self.vars.get(var).cloned();
                let (init, bound, vt, val) = match dom {
                    Domain::Range(a, b) => {
                        let (a, b) = (self.expr(a, Some(&INT))?.0, self.expr(b, Some(&INT))?.0);
                        (format!("int64_t {i} = {a}, {i}e = {b};"), format!("{i}e"), INT, i.clone())
                    }
                    Domain::Each(x) => {
                        let (c, t) = self.expr(x, None)?;
                        let Some(et) = t.elem() else { return err(x.span, format!("can't loop over a `{}`", t)) };
                        (format!("{} {i}l = {c}; int64_t {i} = 0;", mangle(&t)), format!("{i}l.n"), et, format!("{i}l.d[{i}]"))
                    }
                };
                self.vars.insert(var.clone(), (vt.clone(), false));
                let c = self.expr(body, Some(&Type::Bool))?.0;
                match saved { Some(s) => { self.vars.insert(var.clone(), s); } None => { self.vars.remove(var); } }
                let (start, stop) = if *all { ("true", "") } else { ("false", "!") };
                (format!("({{ {init} bool {r} = {start}; for (; {stop}{r} && {i} < {bound}; {i}++) {{ {} v_{var} = {val}; {r} = {c}; }} {r}; }})", mangle(&vt)), Type::Bool)
            }
        })
    }

    fn enum_named(&self, e: &Expr) -> Option<&'a Enum> {
        match &e.kind { ExprKind::Var(n) if !self.vars.contains_key(n) => self.p.enumeration(n), _ => None }
    }

    fn variant(&mut self, r: &Expr, n: &str, args: &[Expr], s: Span) -> Res<(String, Type)> {
        let en = self.enum_named(r).unwrap();
        let Some(k) = en.variants.iter().position(|v| v.0 == n) else { return err(s, format!("`{}` has no variant `{}`", en.name, n)) };
        if en.variants[k].1.len() != args.len() { return err(s, format!("`{}` has {} fields, not {}", n, en.variants[k].1.len(), args.len())) }
        let v = self.fresh();
        let mut c = format!("({{ S_{} {v} = pd_alloc(1, sizeof *{v}); {v}->tag = {k}; ", en.name);
        for ((f, t), a) in en.variants[k].1.iter().zip(args) { let a = self.expr(a, Some(t))?.0; c += &format!("{v}->f{k}_{f} = {a}; ") }
        Ok((format!("{}{v}; }})", c), Type::Struct(en.name.clone())))
    }

    /// Calls by name: builtins, casts, constructors, then user functions.
    fn named(&mut self, n: &str, args: &[Expr], s: Span, want: Option<&Type>) -> Res<(String, Type)> {
        let bytes = Type::List(Box::new(U8));
        let sig: Option<(&str, Vec<(Type, bool)>, Type)> = match n {
            "read_input" => Some(("pd_read_input", vec![], bytes.clone())),
            "read_file" => Some(("pd_read_file", vec![(bytes.clone(), false), (bytes.clone(), true)], Type::Bool)),
            "write_file" => Some(("pd_write_file", vec![(bytes.clone(), false), (bytes.clone(), false)], Type::Bool)),
            "run" => Some(("pd_run", vec![(Type::List(Box::new(bytes.clone())), false), (bytes.clone(), true)], INT)),
            "run_within" => Some(("pd_run_within", vec![(Type::List(Box::new(bytes.clone())), false), (bytes.clone(), true), (INT, false), (INT, false)], INT)),
            "list_dir" => Some(("pd_list_dir", vec![(bytes.clone(), false), (Type::List(Box::new(bytes.clone())), true)], Type::Bool)),
            "args" => Some(("pd_args", vec![], Type::List(Box::new(bytes.clone())))),
            _ => None,
        };
        if let Some((c, ps, t)) = sig {
            if ps.len() != args.len() { return err(s, format!("`{}` takes {} arguments, not {}", n, ps.len(), args.len())) }
            self.ctype(&t);
            let mut cs = vec![];
            for ((pt, m), a) in ps.iter().zip(args) {
                let x = self.expr(a, Some(pt))?.0;
                cs.push(if *m { format!("&{}", x) } else { x });
            }
            return Ok((format!("{}({})", c, cs.join(", ")), t));
        }
        if let (Some(t), [a]) = (if n == "int" { Some(INT) } else { crate::parser::int_type(n) }, args) {
            return Ok((format!("(({}){})", mangle(&t), self.expr(a, None)?.0), t));
        }
        if let (Some((_, t)), [a]) = (self.p.aliases.iter().find(|a| a.0 == n), args) {
            return Ok((self.expr(a, Some(t))?.0, t.clone()));
        }
        match (n, args) {
            ("len", [a]) => {
                let (c, t) = self.expr(a, None)?;
                if t.elem().is_none() { return err(s, format!("a `{}` has no length", t)) }
                return Ok((format!("{}.n", c), INT));
            }
            ("ord", [Expr { kind: ExprKind::Str(b), .. }]) if b.len() == 1 => return Ok((b[0].to_string(), want.filter(|t| t.is_int()).cloned().unwrap_or(INT))),
            ("write", [a]) => {
                let c = self.expr(a, Some(&bytes))?.0;
                let v = self.fresh();
                return Ok((format!("({{ L_u8 {v} = {c}; pd_put({v}.d, {v}.n); }})"), Type::None));
            }
            ("min" | "max", [a, b]) => {
                let (x, y, t) = self.pair(a, b, want)?;
                let (p, q) = (self.fresh(), self.fresh());
                return Ok((format!("({{ {} {p} = {x}, {q} = {y}; {p} {} {q} ? {p} : {q}; }})", mangle(&t), if n == "min" { "<" } else { ">" }), t));
            }
            _ => {}
        }
        if let Some(st) = self.p.structs.iter().find(|x| x.name == n) {
            if st.fields.len() != args.len() { return err(s, format!("`{}` has {} fields, not {}", n, st.fields.len(), args.len())) }
            let mut cs = vec![];
            for ((_, t), a) in st.fields.iter().zip(args) { cs.push(self.expr(a, Some(t))?.0) }
            return Ok((format!("((S_{}){{{}}})", n, cs.join(", ")), Type::Struct(n.into())));
        }
        self.call(n, args, s)
    }
}
