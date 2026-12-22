//! Syntax tree. The checker fills in `Expr::ty` and resolves methods and builtins in place.

#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub struct Span {
    pub line: u32,
    pub col: u32,
    pub end: u32,
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Type {
    Unknown,
    None,
    Bool,
    /// Unbounded integer. Only exists in contracts and other ghost code.
    Math,
    Int { bits: u8, signed: bool },
    Str,
    List(Box<Type>),
    Struct(String),
}

pub const INT: Type = Type::Int { bits: 64, signed: true };
pub const U8: Type = Type::Int { bits: 8, signed: false };

impl Type {
    pub fn is_int(&self) -> bool {
        matches!(self, Type::Int { .. } | Type::Math)
    }
    /// Inclusive value range of a machine integer.
    pub fn range(&self) -> Option<(i128, i128)> {
        match self {
            Type::Int { bits, signed: true } => Some((-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)),
            Type::Int { bits, signed: false } => Some((0, (1i128 << bits) - 1)),
            _ => None,
        }
    }
    pub fn elem(&self) -> Option<Type> {
        match self {
            Type::List(t) => Some((**t).clone()),
            Type::Str => Some(U8),
            _ => None,
        }
    }
}

impl std::fmt::Display for Type {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Type::Unknown => write!(f, "?"),
            Type::None => write!(f, "None"),
            Type::Bool => write!(f, "bool"),
            Type::Math => write!(f, "int"),
            Type::Int { bits: 64, signed: true } => write!(f, "int"),
            Type::Int { bits, signed } => write!(f, "{}{}", if *signed { "i" } else { "u" }, bits),
            Type::Str => write!(f, "str"),
            Type::List(t) => write!(f, "list[{}]", t),
            Type::Struct(n) => write!(f, "{}", n),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp { Add, Sub, Mul, FloorDiv, Mod, Pow, BitAnd, BitOr, BitXor, Shl, Shr }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CmpOp { Lt, Le, Gt, Ge, Eq, Ne, In, NotIn }

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LogicOp { And, Or, Implies }

#[derive(Clone, PartialEq, Debug)]
pub enum Builtin {
    Len, Old, Min, Max, Abs,
    WrapAdd, WrapSub, WrapMul,
    Permutation,
    ReadInput, Print { end: Vec<u8> }, Write,
    Copy, Append, Pop,
}

#[derive(Clone, Debug)]
pub enum Domain {
    Range(Box<Expr>, Box<Expr>),
    Each(Box<Expr>),
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(i128),
    Bool(bool),
    Str(Vec<u8>),
    Var(String),
    Neg(Box<Expr>),
    Not(Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
    /// `a < b <= c`: first operand, then each operator with its right operand.
    Cmp(Box<Expr>, Vec<(CmpOp, Expr)>),
    Logic(LogicOp, Box<Expr>, Box<Expr>),
    /// condition, then, else
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Call(String, Vec<Expr>),
    New(String, Vec<Expr>),
    Builtin(Builtin, Vec<Expr>),
    /// Only between parsing and checking.
    Method(Box<Expr>, String, Vec<Expr>),
    Field(Box<Expr>, String),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    List(Vec<Expr>),
    Repeat(Box<Expr>, Box<Expr>),
    Cast(Type, Box<Expr>),
    /// `all(..)` when `all` is true, otherwise `any(..)`.
    Quant { all: bool, var: String, dom: Domain, body: Box<Expr> },
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
    pub ty: Type,
}

impl Expr {
    pub fn new(kind: ExprKind, span: Span) -> Expr {
        Expr { kind, span, ty: Type::Unknown }
    }
    pub fn typed(kind: ExprKind, span: Span, ty: Type) -> Expr {
        Expr { kind, span, ty }
    }
    /// The variable at the root of a place such as `a.b[i].c`.
    pub fn root(&self) -> Option<&str> {
        match &self.kind {
            ExprKind::Var(n) => Some(n),
            ExprKind::Field(e, _) | ExprKind::Index(e, _) => e.root(),
            _ => None,
        }
    }
    /// Calls `f` on every direct child.
    pub fn children<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        use ExprKind::*;
        match &self.kind {
            Int(_) | Bool(_) | Str(_) | Var(_) => {}
            Neg(a) | Not(a) | Field(a, _) | Cast(_, a) => f(a),
            Bin(_, a, b) | Logic(_, a, b) | Index(a, b) | Repeat(a, b) => { f(a); f(b) }
            Cmp(a, r) => { f(a); r.iter().for_each(|(_, e)| f(e)) }
            Cond(a, b, c) => { f(a); f(b); f(c) }
            Call(_, v) | New(_, v) | Builtin(_, v) | List(v) => v.iter().for_each(|e| f(e)),
            Method(r, _, v) => { f(r); v.iter().for_each(|e| f(e)) }
            Slice(a, b, c) => {
                f(a);
                if let Some(b) = b { f(b) }
                if let Some(c) = c { f(c) }
            }
            Quant { dom, body, .. } => {
                match dom {
                    Domain::Range(a, b) => { f(a); f(b) }
                    Domain::Each(a) => f(a),
                }
                f(body)
            }
        }
    }
    pub fn walk<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        f(self);
        self.children(&mut |c| c.walk(f));
    }
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    /// `ann` is the optional annotation; `ghost` marks proof-only variables.
    Assign { target: Expr, ann: Option<Type>, value: Expr, ghost: bool },
    /// `a, b = x, y`
    Multi(Vec<Expr>, Vec<Expr>),
    Aug(Expr, BinOp, Expr),
    If(Vec<(Expr, Vec<Stmt>)>, Vec<Stmt>),
    While { cond: Expr, spec: LoopSpec, body: Vec<Stmt> },
    For { var: String, lo: Expr, hi: Expr, step: i128, spec: LoopSpec, body: Vec<Stmt> },
    ForEach { index: Option<String>, var: String, iter: Expr, spec: LoopSpec, body: Vec<Stmt> },
    /// Subject, then cases. A case is a variant with a name for each field, or `None` for `_`.
    Match(Expr, Vec<(Option<(String, Vec<String>)>, Vec<Stmt>)>),
    Break,
    Continue,
    Return(Option<Expr>),
    Assert(Expr),
    Assume(Expr),
    Expr(Expr),
    Pass,
}

#[derive(Clone, Debug, Default)]
pub struct LoopSpec {
    pub invariants: Vec<Expr>,
    pub decreases: Vec<Expr>,
    pub diverges: bool,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FuncKind { Exec, Spec, Lemma }

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Func {
    pub name: String,
    pub span: Span,
    pub kind: FuncKind,
    pub params: Vec<Param>,
    pub ret: Type,
    pub requires: Vec<Expr>,
    pub ensures: Vec<Expr>,
    pub decreases: Vec<Expr>,
    pub diverges: bool,
    pub body: Vec<Stmt>,
    /// Filled in by the checker: every local with its type, and whether it is ghost.
    pub locals: Vec<(String, Type, bool)>,
}

#[derive(Clone, Debug)]
pub struct Struct {
    pub name: String,
    pub span: Span,
    pub fields: Vec<(String, Type)>,
    pub invariants: Vec<Expr>,
}

/// Each variant has a name and named fields. Values are immutable and boxed.
#[derive(Clone, Debug)]
pub struct Enum {
    pub name: String,
    pub variants: Vec<(String, Vec<(String, Type)>)>,
}

#[derive(Clone, Debug, Default)]
pub struct Program {
    pub aliases: Vec<(String, Type)>,
    pub enums: Vec<Enum>,
    pub consts: Vec<(String, Expr)>,
    pub structs: Vec<Struct>,
    pub funcs: Vec<Func>,
}

impl Program {
    pub fn strukt(&self, name: &str) -> &Struct {
        self.structs.iter().find(|s| s.name == name).expect("checked struct")
    }
    pub fn enumeration(&self, name: &str) -> Option<&Enum> {
        self.enums.iter().find(|e| e.name == name)
    }
    pub fn func(&self, name: &str) -> &Func {
        self.funcs.iter().find(|f| f.name == name).expect("checked function")
    }
    /// Copy values are duplicated by plain assignment; everything else moves.
    pub fn is_copy(&self, t: &Type) -> bool {
        match t {
            Type::List(_) => false,
            Type::Struct(n) if self.enumeration(n).is_some() => true,
            Type::Struct(n) => self.strukt(n).fields.iter().all(|(_, t)| self.is_copy(t)),
            _ => true,
        }
    }
}

/// Calls `f` on every expression directly inside a statement list, contracts included.
pub fn walk_stmts<'a>(body: &'a [Stmt], f: &mut dyn FnMut(&'a Expr)) {
    fn spec<'a>(s: &'a LoopSpec, f: &mut dyn FnMut(&'a Expr)) {
        s.invariants.iter().chain(&s.decreases).for_each(|e| f(e));
    }
    for s in body {
        match &s.kind {
            StmtKind::Assign { target, value, .. } => { f(target); f(value) }
            StmtKind::Multi(a, b) => a.iter().chain(b).for_each(|e| f(e)),
            StmtKind::Aug(a, _, b) => { f(a); f(b) }
            StmtKind::If(arms, els) => {
                for (c, b) in arms { f(c); walk_stmts(b, f) }
                walk_stmts(els, f)
            }
            StmtKind::While { cond, spec: s, body } => { f(cond); spec(s, f); walk_stmts(body, f) }
            StmtKind::For { lo, hi, spec: s, body, .. } => { f(lo); f(hi); spec(s, f); walk_stmts(body, f) }
            StmtKind::ForEach { iter, spec: s, body, .. } => { f(iter); spec(s, f); walk_stmts(body, f) }
            StmtKind::Match(e, cases) => { f(e); cases.iter().for_each(|(_, b)| walk_stmts(b, f)) }
            StmtKind::Return(Some(e)) | StmtKind::Assert(e) | StmtKind::Assume(e) | StmtKind::Expr(e) => f(e),
            StmtKind::Return(None) | StmtKind::Break | StmtKind::Continue | StmtKind::Pass => {}
        }
    }
}

/// Variables that a statement list may change, including through `mut` parameters.
pub fn assigned(p: &Program, body: &[Stmt], out: &mut Vec<String>) {
    fn add(e: &Expr, out: &mut Vec<String>) {
        if let Some(r) = e.root() {
            if !out.iter().any(|o| o == r) { out.push(r.to_string()) }
        }
    }
    for s in body {
        match &s.kind {
            StmtKind::Assign { target, .. } | StmtKind::Aug(target, ..) => add(target, out),
            StmtKind::Multi(t, _) => t.iter().for_each(|e| add(e, out)),
            StmtKind::If(arms, els) => {
                arms.iter().for_each(|(_, b)| assigned(p, b, out));
                assigned(p, els, out)
            }
            StmtKind::Match(_, cases) => cases.iter().for_each(|(_, b)| assigned(p, b, out)),
            StmtKind::While { body, .. } => assigned(p, body, out),
            StmtKind::For { var, body, .. } => { out.push(var.clone()); assigned(p, body, out) }
            StmtKind::ForEach { index, var, body, .. } => {
                out.extend(index.clone());
                out.push(var.clone());
                assigned(p, body, out)
            }
            _ => {}
        }
        if let StmtKind::Assign { value: e, .. } | StmtKind::Return(Some(e)) | StmtKind::Expr(e) = &s.kind {
            match &e.kind {
                ExprKind::Call(n, args) => {
                    for (prm, a) in p.func(n).params.iter().zip(args) {
                        if prm.mutable { add(a, out) }
                    }
                }
                ExprKind::Builtin(Builtin::Append | Builtin::Pop, args) => add(&args[0], out),
                _ => {}
            }
        }
    }
}
