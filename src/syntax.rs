//! A parser for the part of Bend 3's surface syntax that canonical-bend reads:
//! imports, datatypes, def headers and bodies (matches, lets, rewrites,
//! expressions), and the goal and context bend3 prints for a named hole.
//! Anything outside this fragment parses to `Expr::Unsupported`.

use std::rc::Rc;

#[derive(Clone, Debug, PartialEq)]
pub enum Tok {
    Ident(String),
    NatLit(u64),
    Num(String),
    Str,
    Hole(String),
    Quant(u8),
    Sym(&'static str),
}

#[derive(Clone, Debug)]
pub struct Token {
    pub tok: Tok,
    pub start: usize,
    pub end: usize,
    pub line: usize,
    pub col: usize,
    pub first: bool,
}

const SYMS: &[&str] = &[
    "<&>", "==", "!=", "=>", "->", "<>", "<=", ">=", "&&", "||", "++", "(", ")", "{", "}", "[",
    "]", "<", ">", ",", ":", ";", "=", "@", "+", "-", "*", "/", "%", "~", "&", "|", "!", "^", "?",
    ".", "$", "'", "\\",
];

fn is_ident_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}
fn is_ident_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
}

pub fn lex(src: &str) -> Result<Vec<Token>, String> {
    let b = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    let mut line = 1;
    let mut line_start = 0;
    let mut first = true;
    while i < b.len() {
        let c = b[i];
        if c == b'\n' {
            i += 1;
            line += 1;
            line_start = i;
            first = true;
            continue;
        }
        if c == b' ' || c == b'\t' || c == b'\r' {
            i += 1;
            continue;
        }
        if c == b'#' {
            while i < b.len() && b[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let start = i;
        let col = i - line_start;
        let tok;
        if is_ident_start(c) {
            while i < b.len() && is_ident_char(b[i]) {
                i += 1;
            }
            // a trailing dot is not part of a name
            while i > start + 1 && b[i - 1] == b'.' {
                i -= 1;
            }
            tok = Tok::Ident(src[start..i].to_string());
        } else if c.is_ascii_digit() {
            if c == b'0' && i + 1 < b.len() && (b[i + 1] == b'x' || b[i + 1] == b'b') {
                i += 2;
                while i < b.len() && b[i].is_ascii_alphanumeric() {
                    i += 1;
                }
                tok = Tok::Num(src[start..i].to_string());
            } else {
                while i < b.len() && b[i].is_ascii_digit() {
                    i += 1;
                }
                if i < b.len() && b[i] == b'n' && !(i + 1 < b.len() && is_ident_char(b[i + 1]) && b[i + 1] != b'.') {
                    let v: u64 = src[start..i].parse().map_err(|_| "nat literal too big".to_string())?;
                    i += 1;
                    tok = Tok::NatLit(v);
                } else {
                    if i + 1 < b.len() && b[i] == b'.' && b[i + 1].is_ascii_digit() {
                        i += 1;
                        while i < b.len() && b[i].is_ascii_digit() {
                            i += 1;
                        }
                    }
                    while i < b.len() && b[i].is_ascii_alphabetic() {
                        i += 1;
                    }
                    tok = Tok::Num(src[start..i].to_string());
                }
            }
        } else if c == b'"' {
            i += 1;
            while i < b.len() && b[i] != b'"' {
                if b[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i += 1;
            tok = Tok::Str;
        } else if c == b'\'' && i + 2 < b.len() && (b[i + 2] == b'\'' || b[i + 1] == b'\\') {
            i += 1;
            while i < b.len() && b[i] != b'\'' {
                if b[i] == b'\\' {
                    i += 1;
                }
                i += 1;
            }
            i += 1;
            tok = Tok::Str;
        } else if c == b'&' && i + 1 < b.len() && b[i + 1].is_ascii_digit() {
            i += 2;
            tok = Tok::Quant(b[i - 1] - b'0');
        } else if c == b'?' && i + 1 < b.len() && is_ident_start(b[i + 1]) {
            i += 1;
            while i < b.len() && is_ident_char(b[i]) {
                i += 1;
            }
            tok = Tok::Hole(src[start + 1..i].to_string());
        } else {
            let mut found = None;
            for s in SYMS {
                if src[i..].starts_with(s) {
                    found = Some(*s);
                    break;
                }
            }
            match found {
                Some(s) => {
                    i += s.len();
                    tok = Tok::Sym(s);
                }
                None => return Err(format!("unexpected character {:?} at line {}", c as char, line)),
            }
        }
        toks.push(Token { tok, start, end: i, line, col, first });
        first = false;
    }
    Ok(toks)
}

// ---------------------------------------------------------------------------
// AST

#[derive(Clone, Debug, PartialEq)]
pub enum Expr {
    Var(String),
    /// `+x`, `-x`, `~x`: a variable with a quantity mark (patterns, lambdas).
    QVar(char, String),
    Hole(String, usize),
    Nat(u64),
    NatAdd(u64, Rc<Expr>),
    App(Rc<Expr>, Vec<Expr>),
    Ctor(String, Vec<Expr>),
    TApp(String, Vec<Expr>),
    Lam(String, Rc<Expr>),
    /// `@x:A -> B` (name "_" when non-dependent)
    Pi(String, Rc<Expr>, Rc<Expr>),
    /// `{a == b : T}` as Equal(T, a, b)
    Equal(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Refl,
    Ann(Rc<Expr>, Rc<Expr>),
    Nil,
    Cons(Rc<Expr>, Rc<Expr>),
    Wild,
    Quant(u8),
    QMin(Rc<Expr>, Rc<Expr>),
    /// `%e : P; body`
    Rewrite(Rc<Expr>, Rc<Expr>, Rc<Expr>),
    Match(Vec<Expr>, Vec<(Vec<Expr>, Expr)>),
    Let(String, Rc<Expr>, Rc<Expr>),
    Unsupported(String),
}

impl Expr {
    pub fn unsupported_reason(&self) -> Option<String> {
        let mut out = None;
        self.walk(&mut |e| {
            if let Expr::Unsupported(r) = e {
                if out.is_none() {
                    out = Some(r.clone());
                }
            }
        });
        out
    }

    pub fn walk(&self, f: &mut dyn FnMut(&Expr)) {
        f(self);
        match self {
            Expr::NatAdd(_, e) | Expr::Lam(_, e) => e.walk(f),
            Expr::App(h, a) => {
                h.walk(f);
                for x in a {
                    x.walk(f)
                }
            }
            Expr::Ctor(_, a) | Expr::TApp(_, a) => {
                for x in a {
                    x.walk(f)
                }
            }
            Expr::Pi(_, a, b) | Expr::Ann(a, b) | Expr::Cons(a, b) | Expr::QMin(a, b) => {
                a.walk(f);
                b.walk(f)
            }
            Expr::Equal(a, b, c) | Expr::Rewrite(a, b, c) => {
                a.walk(f);
                b.walk(f);
                c.walk(f)
            }
            Expr::Let(_, a, b) => {
                a.walk(f);
                b.walk(f)
            }
            Expr::Match(s, cs) => {
                for x in s {
                    x.walk(f)
                }
                for (ps, b) in cs {
                    for p in ps {
                        p.walk(f)
                    }
                    b.walk(f)
                }
            }
            _ => {}
        }
    }

    /// Names used free-ish (no binder tracking; used to collect references).
    pub fn names(&self, out: &mut Vec<(String, bool)>) {
        self.walk(&mut |e| match e {
            Expr::Var(n) | Expr::QVar(_, n) => out.push((n.clone(), false)),
            Expr::TApp(n, _) => out.push((n.clone(), false)),
            Expr::Ctor(n, _) => out.push((n.clone(), true)),
            _ => {}
        });
    }

    pub fn mentions(&self, x: &str) -> bool {
        match self {
            Expr::Var(n) | Expr::QVar(_, n) => n == x,
            Expr::Lam(n, b) => n != x && b.mentions(x),
            Expr::Pi(n, a, b) => a.mentions(x) || (n != x && b.mentions(x)),
            Expr::Let(n, a, b) => a.mentions(x) || (n != x && b.mentions(x)),
            Expr::NatAdd(_, e) => e.mentions(x),
            Expr::App(h, a) => h.mentions(x) || a.iter().any(|e| e.mentions(x)),
            Expr::Ctor(_, a) | Expr::TApp(_, a) => a.iter().any(|e| e.mentions(x)),
            Expr::Ann(a, b) | Expr::Cons(a, b) | Expr::QMin(a, b) => a.mentions(x) || b.mentions(x),
            Expr::Equal(a, b, c) | Expr::Rewrite(a, b, c) => a.mentions(x) || b.mentions(x) || c.mentions(x),
            Expr::Match(s, cs) => s.iter().any(|e| e.mentions(x)) || cs.iter().any(|(_, b)| b.mentions(x)),
            _ => false,
        }
    }

    /// Substitutes `v` for the free variable `x` (binders that rebind `x` stop it).
    pub fn subst(&self, x: &str, v: &Expr) -> Expr {
        let s = |e: &Rc<Expr>| Rc::new(e.subst(x, v));
        match self {
            Expr::Var(n) if n == x => v.clone(),
            Expr::Lam(n, b) => {
                if n == x {
                    self.clone()
                } else {
                    Expr::Lam(n.clone(), s(b))
                }
            }
            Expr::Pi(n, a, b) => Expr::Pi(n.clone(), s(a), if n == x { b.clone() } else { s(b) }),
            Expr::Let(n, a, b) => Expr::Let(n.clone(), s(a), if n == x { b.clone() } else { s(b) }),
            Expr::NatAdd(k, e) => Expr::NatAdd(*k, s(e)),
            Expr::App(h, a) => Expr::App(s(h), a.iter().map(|e| e.subst(x, v)).collect()),
            Expr::Ctor(n, a) => Expr::Ctor(n.clone(), a.iter().map(|e| e.subst(x, v)).collect()),
            Expr::TApp(n, a) => Expr::TApp(n.clone(), a.iter().map(|e| e.subst(x, v)).collect()),
            Expr::Ann(a, b) => Expr::Ann(s(a), s(b)),
            Expr::Cons(a, b) => Expr::Cons(s(a), s(b)),
            Expr::QMin(a, b) => Expr::QMin(s(a), s(b)),
            Expr::Equal(a, b, c) => Expr::Equal(s(a), s(b), s(c)),
            Expr::Rewrite(a, b, c) => Expr::Rewrite(s(a), s(b), s(c)),
            Expr::Match(sc, cs) => Expr::Match(
                sc.iter().map(|e| e.subst(x, v)).collect(),
                cs.iter()
                    .map(|(ps, b)| {
                        let bound = ps.iter().any(|p| p.mentions(x));
                        (ps.clone(), if bound { b.clone() } else { b.subst(x, v) })
                    })
                    .collect(),
            ),
            _ => self.clone(),
        }
    }

    /// The type former or def at the head of a type expression.
    pub fn head_name(&self) -> Option<&str> {
        match self {
            Expr::Var(n) | Expr::TApp(n, _) => Some(n),
            Expr::App(h, _) => h.head_name(),
            Expr::Ann(e, _) => e.head_name(),
            _ => None,
        }
    }
}

// ---------------------------------------------------------------------------
// Declarations

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub qty: char, // ' ', '-', '+', '~'
    pub ty: Option<Expr>,
}

#[derive(Clone, Debug)]
pub struct CtorDecl {
    pub name: String,
    pub fields: Vec<(String, Expr)>,
}

#[derive(Clone, Debug)]
pub struct DataDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ctors: Vec<CtorDecl>,
}

#[derive(Clone, Debug)]
pub struct DefDecl {
    pub name: String,
    pub params: Vec<Param>,
    pub ret: Option<Expr>,
    pub body: Result<Expr, String>,
    pub unsafe_: bool,
    /// byte offset of the `def` keyword and of the end of the item
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug)]
pub struct Import {
    pub path: String,
    pub alias: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Module {
    pub imports: Vec<Import>,
    pub datas: Vec<DataDecl>,
    pub defs: Vec<DefDecl>,
    pub errors: Vec<String>,
}

// ---------------------------------------------------------------------------
// Parser

pub struct Parser<'a> {
    toks: &'a [Token],
    pos: usize,
    limit: isize,
    stmt_start: usize,
    depth: usize,
}

type PResult<T> = Result<T, String>;

impl<'a> Parser<'a> {
    pub fn new(toks: &'a [Token]) -> Self {
        Parser { toks, pos: 0, limit: -1, stmt_start: usize::MAX, depth: 0 }
    }


    fn boundary(&self, idx: usize) -> bool {
        match self.toks.get(idx) {
            None => true,
            Some(t) => self.depth == 0 && t.first && (t.col as isize) <= self.limit && idx != self.stmt_start,
        }
    }

    fn peek(&self) -> Option<&'a Tok> {
        if self.boundary(self.pos) {
            None
        } else {
            Some(&self.toks[self.pos].tok)
        }
    }

    fn peek_at(&self, k: usize) -> Option<&'a Tok> {
        for j in 0..=k {
            if self.boundary(self.pos + j) {
                return None;
            }
        }
        Some(&self.toks[self.pos + k].tok)
    }

    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Sym(x)) if *x == s)
    }

    fn same_indent(&self) -> bool {
        match self.toks.get(self.pos) {
            Some(t) => self.depth == 0 && t.first && t.col as isize == self.limit,
            None => false,
        }
    }

    fn adjacent(&self) -> bool {
        self.pos > 0 && self.pos < self.toks.len() && self.toks[self.pos].start == self.toks[self.pos - 1].end
    }

    fn bump(&mut self) -> &'a Token {
        let t = &self.toks[self.pos];
        self.pos += 1;
        t
    }

    fn err<T>(&self, msg: &str) -> PResult<T> {
        let at = match self.toks.get(self.pos) {
            Some(t) => format!("line {} col {} ({:?})", t.line, t.col + 1, t.tok),
            None => "end of input".to_string(),
        };
        Err(format!("{} at {}", msg, at))
    }

    fn expect(&mut self, s: &str) -> PResult<()> {
        if self.is_sym(s) {
            self.bump();
            Ok(())
        } else {
            self.err(&format!("expected '{}'", s))
        }
    }

    fn open(&mut self, s: &str) -> PResult<()> {
        self.expect(s)?;
        self.depth += 1;
        Ok(())
    }

    fn close(&mut self, s: &str) -> PResult<()> {
        if self.is_sym(s) {
            self.depth -= 1;
            self.bump();
            Ok(())
        } else {
            self.err(&format!("expected '{}'", s))
        }
    }

    /// Skips tokens up to the matching close bracket (the open one consumed).
    fn skip_group(&mut self) {
        let mut d = 1;
        while self.pos < self.toks.len() {
            if let Tok::Sym(s) = self.toks[self.pos].tok {
                match s {
                    "(" | "[" | "{" => d += 1,
                    ")" | "]" | "}" => {
                        d -= 1;
                        if d == 0 {
                            self.pos += 1;
                            self.depth -= 1;
                            return;
                        }
                    }
                    _ => {}
                }
            }
            self.pos += 1;
        }
    }

    // -- expressions ------------------------------------------------------

    pub fn expr(&mut self) -> PResult<Expr> {
        match self.peek() {
            Some(Tok::Sym("@")) => {
                self.bump();
                if self.is_sym("-") || self.is_sym("+") || self.is_sym("~") {
                    self.bump();
                }
                let name = self.ident()?;
                self.expect(":")?;
                let dom = self.cons()?;
                self.expect("->")?;
                let cod = self.expr()?;
                return Ok(Expr::Pi(name, Rc::new(dom), Rc::new(cod)));
            }
            Some(Tok::Sym("&")) if matches!(self.peek_at(1), Some(Tok::Ident(_))) => {
                self.bump();
                self.ident()?;
                self.expect(":")?;
                self.cons()?;
                self.expect("->")?;
                self.expr()?;
                return Ok(Expr::Unsupported("dependent pair type".into()));
            }
            Some(Tok::Sym("%")) => {
                self.bump();
                let e = self.expr()?;
                if self.is_sym("@") {
                    return self.err("named rewrite");
                }
                self.expect(":")?;
                let p = self.expr()?;
                self.expect(";")?;
                let b = self.expr()?;
                return Ok(Expr::Rewrite(Rc::new(e), Rc::new(p), Rc::new(b)));
            }
            Some(Tok::Ident(n)) if matches!(self.peek_at(1), Some(Tok::Sym("=>"))) => {
                let n = n.clone();
                self.bump();
                self.bump();
                let b = self.expr()?;
                return Ok(Expr::Lam(n, Rc::new(b)));
            }
            Some(Tok::Sym(q @ ("+" | "-" | "~")))
                if matches!(self.peek_at(1), Some(Tok::Ident(_))) && matches!(self.peek_at(2), Some(Tok::Sym("=>"))) =>
            {
                let _ = q;
                self.bump();
                let n = self.ident()?;
                self.bump();
                let b = self.expr()?;
                return Ok(Expr::Lam(n, Rc::new(b)));
            }
            _ => {}
        }
        let lhs = self.cons()?;
        if self.is_sym("->") {
            self.bump();
            let rhs = self.expr()?;
            return Ok(Expr::Pi("_".into(), Rc::new(lhs), Rc::new(rhs)));
        }
        if self.is_sym("|") || self.is_sym("&") {
            self.bump();
            self.expr()?;
            return Ok(Expr::Unsupported("pair or sum type".into()));
        }
        Ok(lhs)
    }

    fn cons(&mut self) -> PResult<Expr> {
        let a = self.qmin()?;
        if self.is_sym("<>") {
            self.bump();
            let b = self.cons()?;
            return Ok(Expr::Cons(Rc::new(a), Rc::new(b)));
        }
        Ok(a)
    }

    fn qmin(&mut self) -> PResult<Expr> {
        let mut a = self.postfix()?;
        while self.is_sym("<&>") {
            self.bump();
            let b = self.postfix()?;
            a = Expr::QMin(Rc::new(a), Rc::new(b));
        }
        Ok(a)
    }

    fn args(&mut self, close: &str) -> PResult<Vec<Expr>> {
        let mut out = Vec::new();
        if self.is_sym(close) {
            return Ok(out);
        }
        loop {
            out.push(self.expr()?);
            if self.is_sym(",") {
                self.bump();
                continue;
            }
            return Ok(out);
        }
    }

    fn postfix(&mut self) -> PResult<Expr> {
        let mut e = self.atom()?;
        loop {
            if !self.adjacent() {
                break;
            }
            if self.is_sym("!") {
                self.bump();
                continue;
            }
            if self.is_sym("(") {
                self.open("(")?;
                let a = self.args(")")?;
                self.close(")")?;
                e = Expr::App(Rc::new(e), a);
            } else if self.is_sym("{") {
                let name = match &e {
                    Expr::Var(n) => n.clone(),
                    _ => return self.err("constructor after a non-name"),
                };
                self.open("{")?;
                let a = self.args("}")?;
                self.close("}")?;
                e = Expr::Ctor(name, a);
            } else if self.is_sym("<") {
                let name = match &e {
                    Expr::Var(n) => n.clone(),
                    _ => return self.err("type arguments after a non-name"),
                };
                self.open("<")?;
                let a = self.args(">")?;
                self.close(">")?;
                e = Expr::TApp(name, a);
            } else {
                break;
            }
        }
        Ok(e)
    }

    fn ident(&mut self) -> PResult<String> {
        match self.peek() {
            Some(Tok::Ident(n)) => {
                let n = n.clone();
                self.bump();
                Ok(n)
            }
            _ => self.err("expected a name"),
        }
    }

    fn atom(&mut self) -> PResult<Expr> {
        let t = match self.peek() {
            Some(t) => t.clone(),
            None => return self.err("unexpected end of expression"),
        };
        match t {
            Tok::Ident(n) => {
                self.bump();
                if n == "_" {
                    Ok(Expr::Wild)
                } else {
                    Ok(Expr::Var(n))
                }
            }
            Tok::Hole(n) => {
                let start = self.bump().start;
                Ok(Expr::Hole(n, start))
            }
            Tok::NatLit(k) => {
                self.bump();
                if self.adjacent() && self.is_sym("+") {
                    self.bump();
                    let e = self.postfix()?;
                    Ok(Expr::NatAdd(k, Rc::new(e)))
                } else {
                    Ok(Expr::Nat(k))
                }
            }
            Tok::Num(s) => {
                self.bump();
                Ok(Expr::Unsupported(format!("number literal {}", s)))
            }
            Tok::Str => {
                self.bump();
                Ok(Expr::Unsupported("string or char literal".into()))
            }
            Tok::Quant(k) => {
                self.bump();
                Ok(Expr::Quant(k))
            }
            Tok::Sym(q @ ("+" | "-" | "~")) => {
                self.bump();
                if !self.adjacent() {
                    return self.err("operator outside an annotated expression");
                }
                let n = self.ident()?;
                Ok(Expr::QVar(q.chars().next().unwrap(), n))
            }
            Tok::Sym("(") => {
                self.open("(")?;
                if self.is_sym(")") {
                    self.close(")")?;
                    return Ok(Expr::Unsupported("unit".into()));
                }
                let e = self.expr()?;
                if self.is_sym(")") {
                    self.close(")")?;
                    return Ok(e);
                }
                if self.is_sym(":") {
                    self.bump();
                    let t = self.expr()?;
                    self.close(")")?;
                    return Ok(Expr::Ann(Rc::new(e), Rc::new(t)));
                }
                if self.is_sym(",") {
                    self.skip_group();
                    return Ok(Expr::Unsupported("tuple".into()));
                }
                self.skip_group();
                Ok(Expr::Unsupported("operator expression".into()))
            }
            Tok::Sym("{") => {
                self.open("{")?;
                if self.is_sym("==") {
                    self.bump();
                    self.close("}")?;
                    return Ok(Expr::Refl);
                }
                let a = self.expr()?;
                if self.is_sym("==") || self.is_sym("!=") {
                    let neg = self.is_sym("!=");
                    self.bump();
                    let b = self.expr()?;
                    self.expect(":")?;
                    let t = self.expr()?;
                    self.close("}")?;
                    let eq = Expr::Equal(Rc::new(t), Rc::new(a), Rc::new(b));
                    if neg {
                        return Ok(Expr::Pi("_".into(), Rc::new(eq), Rc::new(Expr::Var("Empty".into()))));
                    }
                    return Ok(eq);
                }
                if self.is_sym(":") {
                    self.bump();
                    let t = self.expr()?;
                    self.close("}")?;
                    return Ok(Expr::Ann(Rc::new(a), Rc::new(t)));
                }
                self.err("expected '==' or ':' in braces")
            }
            Tok::Sym("[") => {
                self.open("[")?;
                let mut xs = Vec::new();
                if !self.is_sym("]") {
                    loop {
                        xs.push(self.expr()?);
                        if self.is_sym(",") {
                            self.bump();
                            continue;
                        }
                        break;
                    }
                }
                if !self.is_sym("]") {
                    self.skip_group();
                    return Ok(Expr::Unsupported("array".into()));
                }
                self.close("]")?;
                let mut e = Expr::Nil;
                for x in xs.into_iter().rev() {
                    e = Expr::Cons(Rc::new(x), Rc::new(e));
                }
                Ok(e)
            }
            _ => self.err("unexpected token"),
        }
    }

    // -- statements -------------------------------------------------------

    /// Parses the statement block starting at the next token (which must be
    /// first on its line, or the rest of the current line).
    pub fn block(&mut self) -> PResult<Expr> {
        let t = match self.toks.get(self.pos) {
            Some(t) => t,
            None => return self.err("empty block"),
        };
        if !t.first {
            // body on the same line
            return self.expr();
        }
        let indent = t.col as isize;
        if indent <= self.limit {
            return self.err("empty block");
        }
        let save_limit = self.limit;
        let save_start = self.stmt_start;
        self.limit = indent;
        let r = self.stmts();
        self.limit = save_limit;
        self.stmt_start = save_start;
        r
    }

    fn stmts(&mut self) -> PResult<Expr> {
        // at a statement start
        self.stmt_start = self.pos;
        let t = match self.peek() {
            Some(t) => t.clone(),
            None => return self.err("expected a statement"),
        };
        match t {
            Tok::Ident(ref k) if k == "match" => {
                self.bump();
                let mut scruts = Vec::new();
                while !self.is_sym(":") {
                    if self.peek().is_none() {
                        return self.err("expected ':' after match");
                    }
                    scruts.push(self.postfix()?);
                }
                self.bump();
                let mut cases = Vec::new();
                let ct = match self.toks.get(self.pos) {
                    Some(t) if t.first && (t.col as isize) > self.limit => t,
                    _ => {
                        // a match with no cases
                        return Ok(Expr::Match(scruts, cases));
                    }
                };
                let save_limit = self.limit;
                self.limit = ct.col as isize;
                loop {
                    if !self.same_indent() {
                        break;
                    }
                    self.stmt_start = self.pos;
                    match self.peek() {
                        Some(Tok::Ident(k)) if k == "case" => {}
                        _ => break,
                    }
                    self.bump();
                    let mut pats = Vec::new();
                    while !self.is_sym(":") {
                        if self.peek().is_none() {
                            return self.err("expected ':' after case");
                        }
                        pats.push(self.postfix_cons()?);
                    }
                    self.bump();
                    let body = self.block()?;
                    cases.push((pats, body));
                }
                self.limit = save_limit;
                self.stmt_start = usize::MAX;
                if self.peek().is_some() || self.same_indent() {
                    return self.err("statements after a match");
                }
                Ok(Expr::Match(scruts, cases))
            }
            Tok::Sym("%") => {
                self.bump();
                let e = self.expr()?;
                if self.is_sym("@") {
                    return self.err("named rewrite");
                }
                self.expect(":")?;
                let p = self.expr()?;
                if self.is_sym(";") {
                    self.bump();
                    let b = self.expr()?;
                    return Ok(Expr::Rewrite(Rc::new(e), Rc::new(p), Rc::new(b)));
                }
                if self.peek().is_some() {
                    return self.err("junk after rewrite");
                }
                if !self.same_indent() {
                    return self.err("a rewrite ends its block");
                }
                let b = self.stmts()?;
                Ok(Expr::Rewrite(Rc::new(e), Rc::new(p), Rc::new(b)))
            }
            Tok::Ident(ref k) if k == "return" || k == "do" || k == "import" => self.err("unsupported statement"),
            _ => {
                // simple let?
                let mut k = 0;
                if matches!(t, Tok::Sym("+") | Tok::Sym("-")) {
                    k = 1;
                }
                if let (Some(Tok::Ident(n)), Some(Tok::Sym("="))) = (self.peek_at(k), self.peek_at(k + 1)) {
                    let n = n.clone();
                    for _ in 0..k + 2 {
                        self.bump();
                    }
                    let v = self.expr()?;
                    if self.peek().is_some() {
                        return self.err("junk after let");
                    }
                    if !self.same_indent() {
                        return self.err("a let ends its block");
                    }
                    let b = self.stmts()?;
                    return Ok(Expr::Let(n, Rc::new(v), Rc::new(b)));
                }
                let e = self.expr()?;
                self.stmt_start = usize::MAX;
                if self.is_sym("=") || self.is_sym(":") {
                    return self.err("unsupported let form");
                }
                if self.peek().is_some() {
                    return self.err("junk after expression");
                }
                if self.same_indent() {
                    return self.err("statements after the result");
                }
                Ok(e)
            }
        }
    }

    /// A pattern: a cons-level expression without juxtaposition.
    fn postfix_cons(&mut self) -> PResult<Expr> {
        let a = self.postfix()?;
        if self.is_sym("<>") {
            self.bump();
            let b = self.postfix_cons()?;
            return Ok(Expr::Cons(Rc::new(a), Rc::new(b)));
        }
        Ok(a)
    }

    fn params(&mut self, close: &str, has_ret_default_quant: bool) -> PResult<Vec<Param>> {
        let mut out = Vec::new();
        if self.is_sym(close) {
            return Ok(out);
        }
        loop {
            let mut qty = ' ';
            if let Some(Tok::Sym(q @ ("-" | "+" | "~"))) = self.peek() {
                qty = q.chars().next().unwrap();
                self.bump();
            }
            let name = self.ident()?;
            let ty = if self.is_sym(":") {
                self.bump();
                Some(self.expr()?)
            } else if has_ret_default_quant {
                qty = '-';
                Some(Expr::Var("Quant".into()))
            } else {
                None
            };
            out.push(Param { name, qty, ty });
            if self.is_sym(",") {
                self.bump();
                continue;
            }
            return Ok(out);
        }
    }

    fn skip_item(&mut self) {
        self.pos += 1;
        while self.pos < self.toks.len() {
            let t = &self.toks[self.pos];
            if t.first && t.col == 0 {
                return;
            }
            self.pos += 1;
        }
    }

    fn item_end(&self) -> usize {
        let mut p = self.pos;
        while p < self.toks.len() {
            let t = &self.toks[p];
            if t.first && t.col == 0 {
                break;
            }
            p += 1;
        }
        p
    }

    fn data(&mut self) -> PResult<DataDecl> {
        self.bump(); // type
        let name = self.ident()?;
        let params = if self.is_sym("<") && self.adjacent() {
            self.open("<")?;
            let p = self.params(">", true)?;
            self.close(">")?;
            p
        } else {
            vec![]
        };
        match self.peek() {
            Some(Tok::Ident(k)) if k == "is" => {
                self.bump();
            }
            _ => return self.err("expected 'is'"),
        }
        self.expr()?;
        self.expect(":")?;
        let mut ctors = Vec::new();
        if let Some(t) = self.toks.get(self.pos) {
            if t.first && t.col > 0 {
                self.limit = t.col as isize;
                loop {
                    if !self.same_indent() {
                        break;
                    }
                    self.stmt_start = self.pos;
                    let cname = match self.peek() {
                        Some(Tok::Ident(n)) => n.clone(),
                        _ => break,
                    };
                    self.bump();
                    self.open("{")?;
                    let mut fields = Vec::new();
                    if !self.is_sym("}") {
                        loop {
                            let f = self.ident()?;
                            self.expect(":")?;
                            let ty = self.expr()?;
                            fields.push((f, ty));
                            if self.is_sym(",") {
                                self.bump();
                                continue;
                            }
                            break;
                        }
                    }
                    self.close("}")?;
                    ctors.push(CtorDecl { name: cname, fields });
                }
                self.limit = 0;
            }
        }
        Ok(DataDecl { name, params, ctors })
    }

    fn def(&mut self, unsafe_: bool) -> PResult<DefDecl> {
        let start = self.toks[self.pos].start;
        self.bump(); // def
        let mut name = self.ident()?;
        let mut unsafe_ = unsafe_;
        if self.is_sym("?") {
            self.bump();
            name.push('?');
            unsafe_ = true;
        }
        // does the header have a return type? look for '->' after the params
        self.open("(")?;
        let save = self.pos;
        self.skip_group();
        let has_ret = self.is_sym("->");
        self.pos = save;
        self.depth += 1;
        let params = self.params(")", has_ret)?;
        self.close(")")?;
        let ret = if self.is_sym("->") {
            self.bump();
            Some(self.expr()?)
        } else {
            None
        };
        self.expect(":")?;
        let end_tok = self.item_end();
        let end = if end_tok < self.toks.len() { self.toks[end_tok].start } else { usize::MAX };
        let body = match self.block() {
            Ok(b) => {
                if self.pos < self.toks.len() && !(self.toks[self.pos].first && self.toks[self.pos].col == 0) {
                    Err("trailing tokens in body".to_string())
                } else {
                    Ok(b)
                }
            }
            Err(e) => Err(e),
        };
        self.depth = 0;
        self.pos = end_tok;
        Ok(DefDecl { name, params, ret, body, unsafe_, start, end })
    }
}

/// Parses a module. Import lines are read from the raw text (their paths do
/// not lex), then blanked out.
pub fn parse_module(src: &str) -> Module {
    let mut m = Module::default();
    let mut text = String::with_capacity(src.len());
    for line in src.split_inclusive('\n') {
        if line.starts_with("import ") {
            let rest = line["import ".len()..].trim();
            let mut parts = rest.split_whitespace();
            let path = parts.next().unwrap_or("").to_string();
            let alias = match (parts.next(), parts.next()) {
                (Some("as"), Some(a)) => Some(a.to_string()),
                _ => None,
            };
            m.imports.push(Import { path, alias });
            for c in line.chars() {
                text.push(if c == '\n' { '\n' } else { ' ' });
            }
        } else {
            text.push_str(line);
        }
    }
    let toks = match lex(&text) {
        Ok(t) => t,
        Err(e) => {
            m.errors.push(e);
            return m;
        }
    };
    let mut p = Parser::new(&toks);
    p.limit = 0;
    while p.pos < toks.len() {
        let t = &toks[p.pos];
        if !(t.first && t.col == 0) {
            p.pos += 1;
            continue;
        }
        p.stmt_start = p.pos;
        p.depth = 0;
        p.limit = 0;
        let save = p.pos;
        let r = match &t.tok {
            Tok::Ident(k) if k == "type" => p.data().map(|d| m.datas.push(d)),
            Tok::Ident(k) if k == "def" => p.def(false).map(|d| m.defs.push(d)),
            Tok::Sym("@") => {
                p.bump();
                let is_unsafe = matches!(p.peek(), Some(Tok::Ident(k)) if k == "unsafe");
                if is_unsafe {
                    p.bump();
                }
                match p.toks.get(p.pos) {
                    Some(Token { tok: Tok::Ident(k), .. }) if k == "def" => {
                        p.stmt_start = p.pos;
                        p.def(is_unsafe).map(|d| m.defs.push(d))
                    }
                    _ => Err("unknown attribute".into()),
                }
            }
            _ => {
                p.skip_item();
                Ok(())
            }
        };
        if let Err(e) = r {
            m.errors.push(e);
            p.pos = save;
            p.depth = 0;
            p.skip_item();
        } else {
            // make sure we are at the next top-level item
            p.depth = 0;
            p.limit = 0;
            while p.pos < toks.len() && !(toks[p.pos].first && toks[p.pos].col == 0) {
                p.pos += 1;
            }
        }
    }
    m
}

/// Parses one expression (a goal or a context type printed by bend3).
pub fn parse_expr_str(s: &str) -> Result<Expr, String> {
    let toks = lex(s)?;
    let mut p = Parser::new(&toks);
    p.depth = 1; // no layout
    let e = p.expr()?;
    if p.pos != toks.len() {
        return p.err("trailing tokens");
    }
    Ok(e)
}

/// Hole tokens (`?TODO`) in a source text: byte offset of the `?`.
pub fn todo_offsets(src: &str) -> Vec<usize> {
    let mut out = Vec::new();
    let b = src.as_bytes();
    let mut i = 0;
    let mut in_comment = false;
    let mut in_str = false;
    while i < b.len() {
        let c = b[i];
        if c == b'\n' {
            in_comment = false;
        } else if !in_comment && c == b'"' {
            in_str = !in_str;
        } else if !in_str && c == b'#' {
            in_comment = true;
        } else if !in_comment && !in_str && src[i..].starts_with("?TODO") {
            let after = b.get(i + 5).copied().unwrap_or(b' ');
            let before = if i > 0 { b[i - 1] } else { b' ' };
            if !is_ident_char(after) && !is_ident_char(before) {
                out.push(i);
            }
        }
        i += 1;
    }
    out
}
