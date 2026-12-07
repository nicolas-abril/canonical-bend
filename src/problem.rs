//! Builds a search problem for one hole: the global block (Bend types,
//! constructors, defs with their case trees, the equality primitives), the
//! hole's local context, induction hypotheses and case splits, and the goal.

use crate::env::*;
use crate::kernel::*;
use crate::search::Search;
use crate::syntax::*;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::time::Instant;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Special {
    Type,
    Quant,
    Q(u8),
    QMin,
    Equal,
    Refl,
    Rw,
    Pi,
    Ph,
}

#[derive(Clone, Debug)]
pub enum FieldRef {
    Name(String),
    Binder(usize),
}

#[derive(Clone, Debug)]
pub struct IHMeta {
    pub def: String,
    pub prefix: Vec<String>,
    pub field: FieldRef,
}

#[derive(Clone, Debug)]
pub enum BinderKind {
    Field,
    IH(IHMeta),
    Rebound,
}

#[derive(Clone, Debug)]
pub struct BinderMeta {
    pub name: String,
    pub kind: BinderKind,
}

#[derive(Clone, Debug)]
pub enum PatKind {
    Zero,
    Succ,
    Other,
}

#[derive(Clone, Debug)]
pub struct PatMeta {
    pub ctor: String,
    pub kind: PatKind,
    pub fields: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct CaseMeta {
    pub pats: Vec<PatMeta>,
    pub binders: Vec<BinderMeta>,
}

#[derive(Clone, Debug)]
pub struct SplitMeta {
    pub vars: Vec<String>,
    pub cases: Vec<CaseMeta>,
}

#[derive(Clone, Debug)]
pub enum EKind {
    Special(Special),
    Data(Key),
    Ctor(Key, usize),
    Def(Key),
    Local(String),
    IH(IHMeta),
    Split(SplitMeta),
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub kind: EKind,
    pub name: String,
    pub print: Option<String>,
    pub ty: Expr,
    pub ty_file: usize,
    pub allow_locals: bool,
    pub searchable: bool,
    pub root_only: bool,
}

pub struct Shape {
    pub inputs: Vec<Rc<Shape>>,
}

pub fn shape_of(e: &Expr) -> Rc<Shape> {
    let mut inputs = Vec::new();
    let mut cur = e;
    loop {
        match cur {
            Expr::Pi(_, a, b) => {
                inputs.push(shape_of(a));
                cur = b;
            }
            Expr::Ann(x, _) => cur = x,
            _ => break,
        }
    }
    Rc::new(Shape { inputs })
}

fn shape0() -> Rc<Shape> {
    Rc::new(Shape { inputs: vec![] })
}

struct SBlock {
    names: Vec<String>,
    shapes: Vec<Rc<Shape>>,
}

struct Cx {
    file: usize,
    allow_locals: bool,
    blocks: Vec<SBlock>,
}

/// What the driver knows about the hole.
pub struct HoleInfo<'a> {
    pub file: usize,
    pub def: &'a DefDecl,
    pub def_index: usize,
    pub goal: Expr,
    pub ctx: Vec<(String, Expr)>,
    pub stmt: bool,
    /// (scrutinee, pattern) pairs on the path from the def's body to the hole
    pub path: Vec<(Expr, Expr)>,
}

pub struct Opts {
    pub premises: Vec<String>,
    pub only_premises: bool,
    pub pairs: bool,
    pub max_mem: usize,
}

pub struct Problem {
    pub search: Search,
    pub entries: Vec<Entry>,
    pub notes: Vec<String>,
}

fn v(s: &str) -> Expr {
    Expr::Var(s.to_string())
}
fn pi(x: &str, a: Expr, b: Expr) -> Expr {
    Expr::Pi(x.to_string(), Rc::new(a), Rc::new(b))
}
fn pis(binders: &[(String, Expr)], out: Expr) -> Expr {
    let mut e = out;
    for (n, t) in binders.iter().rev() {
        e = Expr::Pi(n.clone(), Rc::new(t.clone()), Rc::new(e));
    }
    e
}
fn eq(t: Expr, a: Expr, b: Expr) -> Expr {
    Expr::Equal(Rc::new(t), Rc::new(a), Rc::new(b))
}
fn app(h: Expr, a: Vec<Expr>) -> Expr {
    Expr::App(Rc::new(h), a)
}

fn special_entries() -> Vec<(Special, &'static str, Expr, bool)> {
    let ty = || v("%Type");
    vec![
        (Special::Refl, "%refl", pi("A", ty(), pi("a", v("A"), eq(v("A"), v("a"), v("a")))), true),
        (
            Special::Rw,
            "%rw",
            pi(
                "A",
                ty(),
                pi(
                    "a",
                    v("A"),
                    pi(
                        "b",
                        v("A"),
                        pi(
                            "e",
                            eq(v("A"), v("a"), v("b")),
                            pi("P", pi("x", v("A"), ty()), pi("body", app(v("P"), vec![v("a")]), app(v("P"), vec![v("b")]))),
                        ),
                    ),
                ),
            ),
            true,
        ),
        (Special::Equal, "%Equal", pi("A", ty(), pi("a", v("A"), pi("b", v("A"), ty()))), true),
        (Special::Q(0), "%q0", v("%Quant"), true),
        (Special::Q(1), "%q1", v("%Quant"), true),
        (Special::Q(2), "%q2", v("%Quant"), true),
        (Special::Type, "%Type", ty(), false),
        (Special::Quant, "%Quant", ty(), false),
        (Special::QMin, "%qmin", pi("_", v("%Quant"), pi("_", v("%Quant"), v("%Quant"))), false),
        (Special::Pi, "%Pi", pi("A", ty(), pi("B", pi("x", v("A"), ty()), ty())), false),
        (Special::Ph, "%ph", ty(), false),
    ]
}

enum Pat {
    Var(String),
    Wild,
    Ctor(usize, Vec<Pat>),
}

struct Row {
    pats: Vec<Pat>,
    body: Expr,
}

pub struct Builder<'w> {
    w: &'w World,
    hole_file: usize,
    pub entries: Vec<Entry>,
    key_index: HashMap<Key, usize>,
    special_index: HashMap<String, usize>,
    local_index: HashMap<String, usize>,
    shapes: Vec<Rc<Shape>>,
    k: Kernel,
    notes: Vec<String>,
}

type R<T> = Result<T, String>;

impl<'w> Builder<'w> {
    // -- name lookup -------------------------------------------------------

    fn root_index(&self, cx: &Cx, name: &str) -> Option<usize> {
        if let Some(&i) = self.special_index.get(name) {
            return Some(i);
        }
        if cx.allow_locals {
            if let Some(&i) = self.local_index.get(name) {
                return Some(i);
            }
        }
        let k = self.w.resolve(cx.file, name, false)?;
        self.key_index.get(&k).copied()
    }

    fn lookup(&self, cx: &Cx, name: &str) -> Option<(u32, u32, Rc<Shape>)> {
        for (pos, b) in cx.blocks.iter().enumerate().rev() {
            if let Some(i) = b.names.iter().rposition(|n| n == name) {
                return Some(((cx.blocks.len() - 1 - pos) as u32, i as u32, b.shapes[i].clone()));
            }
        }
        let i = self.root_index(cx, name)?;
        Some((cx.blocks.len() as u32, i as u32, self.shapes[i].clone()))
    }

    fn ctor_index(&self, file: usize, name: &str) -> Option<usize> {
        let k = self.w.resolve(file, name, true)?;
        self.key_index.get(&k).copied()
    }

    fn base_ctor(&self, name: &str) -> R<usize> {
        let k = Key { file: BASE, kind: 'C', name: name.to_string() };
        self.key_index.get(&k).copied().ok_or_else(|| format!("Base constructor {} missing", name))
    }

    fn special(&self, name: &str) -> usize {
        self.special_index[name]
    }

    // -- compiling ASTs into fixed metavariables ----------------------------

    fn placeholder(&mut self, cx: &mut Cx, shape: &Rc<Shape>) -> MVarId {
        let names: Vec<String> = (0..shape.inputs.len()).map(|i| format!("%p{}", i)).collect();
        let d = if names.is_empty() { cx.blocks.len() } else { cx.blocks.len() + 1 };
        let a = Assignment { debruijn: d as u32, index: self.special("%ph") as u32, args: Rc::from(Vec::new()) };
        self.k.new_mvar(names, Some(a))
    }

    fn compile_term(&mut self, cx: &mut Cx, e: &Expr, shape: &Rc<Shape>) -> R<MVarId> {
        let arity = shape.inputs.len();
        let mut binders = Vec::new();
        let mut body = e;
        while binders.len() < arity {
            match body {
                Expr::Lam(n, b) => {
                    binders.push(n.clone());
                    body = b;
                }
                Expr::Ann(x, _) if matches!(**x, Expr::Lam(..)) => body = x,
                _ => break,
            }
        }
        let mut extra = Vec::new();
        while binders.len() < arity {
            let n = format!("%eta{}", binders.len());
            extra.push(Expr::Var(n.clone()));
            binders.push(n);
        }
        if arity > 0 {
            cx.blocks.push(SBlock { names: binders.clone(), shapes: shape.inputs.clone() });
        }
        let r = self.compile_app(cx, body, extra);
        if arity > 0 {
            cx.blocks.pop();
        }
        let a = r?;
        Ok(self.k.new_mvar(binders, Some(a)))
    }

    fn head(&self, cx: &Cx, i: usize) -> (u32, u32, Rc<Shape>) {
        (cx.blocks.len() as u32, i as u32, self.shapes[i].clone())
    }

    fn compile_app(&mut self, cx: &mut Cx, e: &Expr, extra: Vec<Expr>) -> R<Assignment> {
        let (head, args): ((u32, u32, Rc<Shape>), Vec<Expr>) = match e {
            Expr::Ann(x, _) => return self.compile_app(cx, x, extra),
            Expr::App(h, a) => {
                if let Expr::Var(n) = &**h {
                    if n == "Kind" && self.lookup(cx, n).is_none() {
                        return self.compile_app(cx, &v("%Type"), extra);
                    }
                }
                let mut all = a.clone();
                all.extend(extra);
                return self.compile_app(cx, h, all);
            }
            Expr::Var(n) | Expr::QVar(_, n) => match self.lookup(cx, n) {
                Some(h) => (h, extra),
                None => {
                    let sp = match n.as_str() {
                        "Type" | "Data" => "%Type",
                        "Quant" => "%Quant",
                        _ => return Err(format!("unknown name {}", n)),
                    };
                    (self.head(cx, self.special(sp)), extra)
                }
            },
            Expr::TApp(n, targs) => {
                let h = self.lookup(cx, n).ok_or_else(|| format!("unknown type {}", n))?;
                let mut targs = targs.clone();
                if let Some(k) = self.w.resolve(cx.file, n, false) {
                    if let Some(d) = self.w.data(&k) {
                        if targs.len() < d.params.len() {
                            let mut missing = d.params.len() - targs.len();
                            let mut it = targs.into_iter();
                            let mut out = Vec::new();
                            for p in &d.params {
                                let is_q = matches!(&p.ty, Some(Expr::Var(q)) if q == "Quant");
                                if is_q && missing > 0 {
                                    out.push(Expr::Quant(1));
                                    missing -= 1;
                                } else if let Some(x) = it.next() {
                                    out.push(x);
                                }
                            }
                            targs = out;
                        }
                    }
                }
                targs.extend(extra);
                (h, targs)
            }
            Expr::Ctor(n, fields) => {
                let i = self.ctor_index(cx.file, n).ok_or_else(|| format!("unknown constructor {}", n))?;
                return self.ctor_app(cx, i, fields.clone(), extra);
            }
            Expr::Nat(k) => {
                if *k == 0 {
                    let z = self.base_ctor("Zero")?;
                    return self.ctor_app(cx, z, vec![], extra);
                }
                let s = self.base_ctor("Succ")?;
                return self.ctor_app(cx, s, vec![Expr::Nat(k - 1)], extra);
            }
            Expr::NatAdd(k, x) => {
                if *k == 0 {
                    return self.compile_app(cx, x, extra);
                }
                let s = self.base_ctor("Succ")?;
                let inner = if *k == 1 { (**x).clone() } else { Expr::NatAdd(k - 1, x.clone()) };
                return self.ctor_app(cx, s, vec![inner], extra);
            }
            Expr::Nil => {
                let n = self.base_ctor("Nil")?;
                return self.ctor_app(cx, n, vec![], extra);
            }
            Expr::Cons(h, t) => {
                let c = self.base_ctor("Con")?;
                return self.ctor_app(cx, c, vec![(**h).clone(), (**t).clone()], extra);
            }
            Expr::Equal(t, a, b) => (self.head(cx, self.special("%Equal")), vec![(**t).clone(), (**a).clone(), (**b).clone()]),
            Expr::Pi(x, a, b) => (
                self.head(cx, self.special("%Pi")),
                vec![(**a).clone(), Expr::Lam(x.clone(), b.clone())],
            ),
            Expr::Quant(k) => (self.head(cx, self.special(&format!("%q{}", k.min(&2)))), extra),
            Expr::QMin(a, b) => (self.head(cx, self.special("%qmin")), vec![(**a).clone(), (**b).clone()]),
            Expr::Unsupported(r) => return Err(r.clone()),
            Expr::Refl => return Err("{==} inside a type".into()),
            Expr::Rewrite(..) => return Err("rewrite inside a type".into()),
            Expr::Match(..) => return Err("match inside a term".into()),
            Expr::Let(..) => return Err("let inside a term".into()),
            Expr::Lam(..) => return Err("lambda in a non-function position".into()),
            Expr::Hole(..) => return Err("hole".into()),
            Expr::Wild => return Err("wildcard".into()),
        };
        let (d, i, hs) = head;
        if args.len() != hs.inputs.len() {
            return Err(format!("partial or over-application ({} of {} arguments)", args.len(), hs.inputs.len()));
        }
        let mut out = Vec::new();
        for (j, a) in args.iter().enumerate() {
            out.push(self.compile_term(cx, a, &hs.inputs[j].clone())?);
        }
        Ok(Assignment { debruijn: d, index: i, args: Rc::from(out) })
    }

    fn ctor_app(&mut self, cx: &mut Cx, i: usize, fields: Vec<Expr>, extra: Vec<Expr>) -> R<Assignment> {
        let np = match &self.entries[i].kind {
            EKind::Ctor(_, np) => *np,
            _ => return Err("not a constructor".into()),
        };
        let hs = self.shapes[i].clone();
        let nf = hs.inputs.len() - np;
        let mut fields = fields;
        fields.extend(extra);
        if fields.len() != nf {
            return Err(format!("constructor with {} of {} fields", fields.len(), nf));
        }
        let mut out = Vec::new();
        for j in 0..np {
            out.push(self.placeholder(cx, &hs.inputs[j].clone()));
        }
        for (j, f) in fields.iter().enumerate() {
            out.push(self.compile_term(cx, f, &hs.inputs[np + j].clone())?);
        }
        Ok(Assignment { debruijn: cx.blocks.len() as u32, index: i as u32, args: Rc::from(out) })
    }

    fn compile_type(&mut self, cx: &mut Cx, e: &Expr) -> R<Rc<TypeMVar>> {
        let mut tele: Vec<(String, Expr)> = Vec::new();
        let mut cur = e;
        loop {
            match cur {
                Expr::Pi(x, a, b) => {
                    tele.push((x.clone(), (**a).clone()));
                    cur = b;
                }
                Expr::Ann(x, _) => cur = x,
                _ => break,
            }
        }
        if tele.is_empty() {
            let out = self.compile_term(cx, cur, &shape0())?;
            return Ok(Rc::new(TypeMVar { inputs: vec![], output: out }));
        }
        let names: Vec<String> = tele.iter().map(|(n, _)| n.clone()).collect();
        let shapes: Vec<Rc<Shape>> = tele.iter().map(|(_, t)| shape_of(t)).collect();
        cx.blocks.push(SBlock { names: names.clone(), shapes });
        let mut inputs = Vec::new();
        let mut err = None;
        for (_, t) in &tele {
            match self.compile_type(cx, t) {
                Ok(t) => inputs.push(t),
                Err(e) => {
                    err = Some(e);
                    break;
                }
            }
        }
        let out = if err.is_none() { Some(self.compile_app(cx, cur, vec![])) } else { None };
        cx.blocks.pop();
        if let Some(e) = err {
            return Err(e);
        }
        let a = out.unwrap()?;
        let output = self.k.new_mvar(names, Some(a));
        Ok(Rc::new(TypeMVar { inputs, output }))
    }

    // -- case trees ----------------------------------------------------------

    fn to_pat(&self, file: usize, e: &Expr) -> R<Pat> {
        Ok(match e {
            Expr::Var(n) | Expr::QVar(_, n) => Pat::Var(n.clone()),
            Expr::Wild => Pat::Wild,
            Expr::Ann(x, _) => return self.to_pat(file, x),
            Expr::Nat(0) => Pat::Ctor(self.base_ctor("Zero")?, vec![]),
            Expr::Nat(k) => Pat::Ctor(self.base_ctor("Succ")?, vec![self.to_pat(file, &Expr::Nat(k - 1))?]),
            Expr::NatAdd(0, x) => return self.to_pat(file, x),
            Expr::NatAdd(k, x) => {
                Pat::Ctor(self.base_ctor("Succ")?, vec![self.to_pat(file, &Expr::NatAdd(k - 1, x.clone()))?])
            }
            Expr::Nil => Pat::Ctor(self.base_ctor("Nil")?, vec![]),
            Expr::Cons(h, t) => Pat::Ctor(self.base_ctor("Con")?, vec![self.to_pat(file, h)?, self.to_pat(file, t)?]),
            Expr::Ctor(n, a) => {
                let i = self.ctor_index(file, n).ok_or_else(|| format!("unknown constructor {}", n))?;
                let mut ps = Vec::new();
                for x in a {
                    ps.push(self.to_pat(file, x)?);
                }
                Pat::Ctor(i, ps)
            }
            _ => return Err("unsupported pattern".into()),
        })
    }

    fn ctor_info(&self, i: usize) -> R<(usize, Vec<Rc<Shape>>, Vec<usize>)> {
        // (number of params, field shapes, sibling constructor indices)
        let (key, np) = match &self.entries[i].kind {
            EKind::Ctor(k, np) => (k.clone(), *np),
            _ => return Err("not a constructor".into()),
        };
        let shapes = self.shapes[i].inputs[np..].to_vec();
        let (d, _) = self.w.ctor(&key).ok_or("constructor without datatype")?;
        let mut sibs = Vec::new();
        for c in &d.ctors {
            let ck = Key { file: key.file, kind: 'C', name: c.name.clone() };
            sibs.push(*self.key_index.get(&ck).ok_or("missing sibling constructor")?);
        }
        Ok((np, shapes, sibs))
    }

    fn leaf(&mut self, file: usize, body: &Expr, shapes: &[Rc<Shape>]) -> R<CaseTree> {
        let names: Vec<String> = (0..shapes.len()).map(|i| format!("%s{}", i)).collect();
        let mut cx = Cx { file, allow_locals: false, blocks: vec![] };
        if !names.is_empty() {
            cx.blocks.push(SBlock { names: names.clone(), shapes: shapes.to_vec() });
        }
        let a = self.compile_app(&mut cx, body, vec![])?;
        Ok(CaseTree::Leaf(self.k.new_mvar(names, Some(a))))
    }

    fn ct(&mut self, file: usize, body: &Expr, shapes: &mut Vec<Rc<Shape>>) -> R<CaseTree> {
        match body {
            Expr::Let(x, val, b) => {
                let b2 = b.subst(x, val);
                self.ct(file, &b2, shapes)
            }
            Expr::Ann(x, _) => self.ct(file, x, shapes),
            Expr::Match(scruts, cases) => {
                let mut cols = Vec::new();
                for s in scruts {
                    match s {
                        Expr::Var(n) | Expr::QVar(_, n) if n.starts_with("%s") => {
                            cols.push(n[2..].parse::<usize>().map_err(|_| "bad slot")?);
                        }
                        _ => return Err("match on a non-variable".into()),
                    }
                }
                let mut rows = Vec::new();
                for (ps, b) in cases {
                    if ps.len() != cols.len() {
                        return Err("case arity".into());
                    }
                    let mut pats = Vec::new();
                    for p in ps {
                        pats.push(self.to_pat(file, p)?);
                    }
                    rows.push(Row { pats, body: b.clone() });
                }
                self.mc(file, cols, rows, shapes)
            }
            _ => self.leaf(file, body, shapes),
        }
    }

    fn mc(&mut self, file: usize, cols: Vec<usize>, mut rows: Vec<Row>, shapes: &mut Vec<Rc<Shape>>) -> R<CaseTree> {
        if rows.is_empty() {
            return Ok(CaseTree::Fail);
        }
        let c = rows[0].pats.iter().position(|p| matches!(p, Pat::Ctor(..)));
        let c = match c {
            None => {
                let row = rows.swap_remove(0);
                let mut body = row.body;
                for (j, p) in row.pats.iter().enumerate() {
                    if let Pat::Var(n) = p {
                        body = body.subst(n, &Expr::Var(format!("%s{}", cols[j])));
                    }
                }
                return self.ct(file, &body, shapes);
            }
            Some(c) => c,
        };
        let ci0 = match &rows[0].pats[c] {
            Pat::Ctor(i, _) => *i,
            _ => unreachable!(),
        };
        let (_, _, sibs) = self.ctor_info(ci0)?;
        let s = cols[c];
        let mut branches = Vec::new();
        for ci in sibs {
            let (_, fshapes, _) = self.ctor_info(ci)?;
            let nf = fshapes.len();
            let base = shapes.len();
            shapes.extend(fshapes.iter().cloned());
            let mut cols2 = cols.clone();
            cols2.splice(c..c + 1, base..base + nf);
            let mut rows2 = Vec::new();
            for row in &rows {
                let mut body = row.body.clone();
                let sub: Vec<Pat> = match &row.pats[c] {
                    Pat::Ctor(cj, ps) => {
                        if *cj != ci {
                            continue;
                        }
                        if ps.len() != nf {
                            shapes.truncate(base);
                            return Err("constructor pattern arity".into());
                        }
                        ps.iter().map(clone_pat).collect()
                    }
                    Pat::Var(n) => {
                        body = body.subst(n, &Expr::Var(format!("%s{}", s)));
                        (0..nf).map(|_| Pat::Wild).collect()
                    }
                    Pat::Wild => (0..nf).map(|_| Pat::Wild).collect(),
                };
                let mut pats: Vec<Pat> = Vec::new();
                for (j, p) in row.pats.iter().enumerate() {
                    if j == c {
                        pats.extend(sub.iter().map(clone_pat));
                    } else {
                        pats.push(clone_pat(p));
                    }
                }
                rows2.push(Row { pats, body });
            }
            let sub = self.mc(file, cols2, rows2, shapes);
            shapes.truncate(base);
            branches.push((ci as u32, sub?));
        }
        Ok(CaseTree::Switch(s, branches))
    }

    fn rules_for(&mut self, key: &Key) -> R<CaseTree> {
        let d = self.w.def(key).ok_or("no def")?.clone();
        if d.unsafe_ {
            return Err("unsafe def".into());
        }
        let mut body = d.body.clone()?;
        let full = shape_of(&def_type(&d).ok_or("untyped def")?);
        let mut shapes: Vec<Rc<Shape>> = Vec::new();
        for (i, p) in d.params.iter().enumerate() {
            body = body.subst(&p.name, &Expr::Var(format!("%s{}", i)));
            shapes.push(full.inputs[i].clone());
        }
        while shapes.len() < full.inputs.len() {
            let i = shapes.len();
            match body {
                Expr::Lam(n, b) => {
                    body = b.subst(&n, &Expr::Var(format!("%s{}", i)));
                    shapes.push(full.inputs[i].clone());
                }
                _ => return Err("def returns a function without a lambda".into()),
            }
        }
        self.ct(key.file, &body, &mut shapes)
    }
}

fn clone_pat(p: &Pat) -> Pat {
    match p {
        Pat::Var(n) => Pat::Var(n.clone()),
        Pat::Wild => Pat::Wild,
        Pat::Ctor(i, ps) => Pat::Ctor(*i, ps.iter().map(clone_pat).collect()),
    }
}

pub fn def_type(d: &DefDecl) -> Option<Expr> {
    let ret = d.ret.clone()?;
    let mut bs = Vec::new();
    for p in &d.params {
        bs.push((p.name.clone(), p.ty.clone()?));
    }
    Some(pis(&bs, ret))
}

fn data_type(d: &DataDecl) -> Option<Expr> {
    let mut bs = Vec::new();
    for p in &d.params {
        bs.push((p.name.clone(), p.ty.clone()?));
    }
    Some(pis(&bs, v("%Type")))
}

fn ctor_type(d: &DataDecl, key: &Key, c: &CtorDecl) -> Option<Expr> {
    let mut bs = Vec::new();
    for p in &d.params {
        bs.push((p.name.clone(), p.ty.clone()?));
    }
    for (f, t) in &c.fields {
        bs.push((f.clone(), t.clone()));
    }
    let dk = Key { file: key.file, kind: 'T', name: d.name.clone() };
    let out = Expr::TApp(dk.encode(), d.params.iter().map(|p| v(&p.name)).collect());
    Some(pis(&bs, out))
}

fn uniq(base: &str, used: &mut HashSet<String>) -> String {
    let mut n = base.to_string();
    let mut k = 2;
    while used.contains(&n) {
        n = format!("{}{}", base, k);
        k += 1;
    }
    used.insert(n.clone());
    n
}

/// Variables bound strictly inside a pattern.
fn inner_vars(p: &Expr, top: bool, out: &mut Vec<String>) {
    match p {
        Expr::Var(n) | Expr::QVar(_, n) => {
            if !top {
                out.push(n.clone())
            }
        }
        Expr::NatAdd(_, x) => inner_vars(x, false, out),
        Expr::Ctor(_, a) => {
            for x in a {
                inner_vars(x, false, out)
            }
        }
        Expr::Cons(h, t) => {
            inner_vars(h, false, out);
            inner_vars(t, false, out)
        }
        Expr::Ann(x, _) => inner_vars(x, top, out),
        _ => {}
    }
}

pub fn build(w: &World, hole: &HoleInfo, opts: &Opts) -> R<Problem> {
    let hf = hole.file;
    let mut b = Builder {
        w,
        hole_file: hf,
        entries: vec![],
        key_index: HashMap::new(),
        special_index: HashMap::new(),
        local_index: HashMap::new(),
        shapes: vec![],
        k: Kernel::new(),
        notes: vec![],
    };
    let local_names: HashSet<String> = hole.ctx.iter().map(|(n, _)| n.clone()).collect();

    // -- premises ------------------------------------------------------------
    let mut premises: Vec<Key> = Vec::new();
    let push_def = |premises: &mut Vec<Key>, k: Key| {
        if k.kind == 'D' && !premises.contains(&k) {
            premises.push(k);
        }
    };
    for n in ["Equal.sym", "Equal.trans", "Equal.cong"] {
        push_def(&mut premises, Key { file: BASE, kind: 'D', name: n.into() });
    }
    let mut mentioned: Vec<(String, bool)> = Vec::new();
    hole.goal.names(&mut mentioned);
    for (_, t) in &hole.ctx {
        t.names(&mut mentioned);
    }
    for (n, c) in &mentioned {
        if *c || local_names.contains(n) {
            continue;
        }
        if let Some(k) = w.resolve(hf, n, false) {
            push_def(&mut premises, k);
        }
    }
    if !opts.only_premises {
        for (i, d) in w.files[hf].module.defs.iter().enumerate() {
            if i < hole.def_index && !d.unsafe_ && d.ret.is_some() {
                push_def(&mut premises, Key { file: hf, kind: 'D', name: d.name.clone() });
            }
        }
        for (_, g) in &w.files[hf].imports {
            for d in &w.files[*g].module.defs {
                if !d.unsafe_ && d.ret.is_some() {
                    push_def(&mut premises, Key { file: *g, kind: 'D', name: d.name.clone() });
                }
            }
        }
    }
    for p in &opts.premises {
        match w.resolve(hf, p, false) {
            Some(k) if k.kind == 'D' => push_def(&mut premises, k),
            _ => b.notes.push(format!("premise {} not found", p)),
        }
    }
    let self_key = Key { file: hf, kind: 'D', name: hole.def.name.clone() };
    premises.retain(|k| *k != self_key);

    // -- closure of the needed globals -----------------------------------------
    let mut included: Vec<Key> = Vec::new();
    let mut seen: HashSet<Key> = HashSet::new();
    let mut work: Vec<Key> = Vec::new();
    let add_refs = |file: usize, e: &Expr, bound: &HashSet<String>, work: &mut Vec<Key>| {
        let mut ns = Vec::new();
        e.names(&mut ns);
        for (n, c) in ns {
            if !c && bound.contains(&n) {
                continue;
            }
            if let Some(k) = w.resolve(file, &n, c) {
                let k = if k.kind == 'C' {
                    match w.data(&k) {
                        Some(d) => Key { file: k.file, kind: 'T', name: d.name.clone() },
                        None => continue,
                    }
                } else {
                    k
                };
                work.push(k);
            }
        }
    };
    let mut search_datas: HashSet<Key> = HashSet::new();
    {
        let mut seeds = Vec::new();
        add_refs(hf, &hole.goal, &local_names, &mut seeds);
        for (_, t) in &hole.ctx {
            add_refs(hf, t, &local_names, &mut seeds);
        }
        for k in &premises {
            if let Some(d) = w.def(k) {
                let bound: HashSet<String> = d.params.iter().map(|p| p.name.clone()).collect();
                for p in &d.params {
                    if let Some(t) = &p.ty {
                        add_refs(k.file, t, &bound, &mut seeds);
                    }
                }
                if let Some(r) = &d.ret {
                    add_refs(k.file, r, &bound, &mut seeds);
                }
            }
        }
        for k in &seeds {
            if k.kind == 'T' {
                search_datas.insert(k.clone());
            }
        }
        work.extend(seeds);
        work.extend(premises.iter().cloned());
        for n in ["Nat", "List", "Empty"] {
            work.push(Key { file: BASE, kind: 'T', name: n.into() });
        }
    }
    while let Some(k) = work.pop() {
        if seen.contains(&k) {
            continue;
        }
        seen.insert(k.clone());
        match k.kind {
            'T' => {
                let d = match w.data(&k) {
                    Some(d) => d,
                    None => continue,
                };
                let mut bound: HashSet<String> = d.params.iter().map(|p| p.name.clone()).collect();
                for p in &d.params {
                    if let Some(t) = &p.ty {
                        add_refs(k.file, t, &bound, &mut work);
                    }
                }
                for c in &d.ctors {
                    for (f, _) in &c.fields {
                        bound.insert(f.clone());
                    }
                    for (_, t) in &c.fields {
                        add_refs(k.file, t, &bound, &mut work);
                    }
                }
                included.push(k);
            }
            'D' => {
                let d = match w.def(&k) {
                    Some(d) => d,
                    None => continue,
                };
                if def_type(d).is_none() {
                    continue;
                }
                let bound: HashSet<String> = d.params.iter().map(|p| p.name.clone()).collect();
                for p in &d.params {
                    if let Some(t) = &p.ty {
                        add_refs(k.file, t, &bound, &mut work);
                    }
                }
                if let Some(r) = &d.ret {
                    add_refs(k.file, r, &bound, &mut work);
                }
                if let Ok(body) = &d.body {
                    add_refs(k.file, body, &bound, &mut work);
                }
                included.push(k);
            }
            _ => {}
        }
    }
    included.sort_by_key(|k| (k.kind != 'T', k.file, k.name.clone()));

    // -- entries -----------------------------------------------------------------
    for (sp, name, ty, searchable) in special_entries() {
        b.special_index.insert(name.to_string(), b.entries.len());
        b.entries.push(Entry {
            kind: EKind::Special(sp),
            name: name.into(),
            print: None,
            ty,
            ty_file: BASE,
            allow_locals: false,
            searchable,
            root_only: false,
        });
    }
    // locals
    for (n, t) in &hole.ctx {
        b.local_index.insert(n.clone(), b.entries.len());
        b.entries.push(Entry {
            kind: EKind::Local(n.clone()),
            name: n.clone(),
            print: Some(n.clone()),
            ty: t.clone(),
            ty_file: hf,
            allow_locals: true,
            searchable: true,
            root_only: false,
        });
    }
    // globals
    let premise_set: HashSet<Key> = premises.iter().cloned().collect();
    for k in &included {
        match k.kind {
            'T' => {
                let d = w.data(k).unwrap();
                let ty = match data_type(d) {
                    Some(t) => t,
                    None => continue,
                };
                let print = w.surface(hf, k);
                b.key_index.insert(k.clone(), b.entries.len());
                b.entries.push(Entry {
                    kind: EKind::Data(k.clone()),
                    name: k.encode(),
                    searchable: print.is_some() && search_datas.contains(k),
                    print,
                    ty,
                    ty_file: k.file,
                    allow_locals: false,
                    root_only: false,
                });
                for c in &d.ctors {
                    let ck = Key { file: k.file, kind: 'C', name: c.name.clone() };
                    let print = w.surface(hf, &ck);
                    let ty = ctor_type(d, k, c).unwrap();
                    b.key_index.insert(ck.clone(), b.entries.len());
                    b.entries.push(Entry {
                        kind: EKind::Ctor(ck.clone(), d.params.len()),
                        name: ck.encode(),
                        searchable: print.is_some() && search_datas.contains(k),
                        print,
                        ty,
                        ty_file: k.file,
                        allow_locals: false,
                        root_only: false,
                    });
                }
            }
            'D' => {
                let d = w.def(k).unwrap();
                let print = w.surface(hf, k);
                b.key_index.insert(k.clone(), b.entries.len());
                b.entries.push(Entry {
                    kind: EKind::Def(k.clone()),
                    name: k.encode(),
                    searchable: print.is_some() && premise_set.contains(k),
                    print,
                    ty: def_type(d).unwrap(),
                    ty_file: k.file,
                    allow_locals: false,
                    root_only: false,
                });
            }
            _ => {}
        }
    }

    // -- induction hypotheses from the path ------------------------------------------
    let def = hole.def;
    let ctx_ty = |n: &str| hole.ctx.iter().rev().find(|(m, _)| m == n).map(|(_, t)| t.clone());
    let typed_params = def.ret.is_some() && def.params.iter().all(|p| p.ty.is_some()) && !def.unsafe_;
    let def_print = def.name.clone();
    let prefix_ok = |k: usize| -> bool {
        def.params[..k].iter().all(|p| match (ctx_ty(&p.name), &p.ty) {
            (Some(t), Some(pt)) => t == *pt || t.head_name() == pt.head_name(),
            _ => false,
        })
    };
    // IH type for param k at field `f`: Π(later params). ret[p_k := f]
    let ih_type = |k: usize, f: &Expr| -> Expr {
        let pk = &def.params[k].name;
        let mut bs = Vec::new();
        for p in &def.params[k + 1..] {
            bs.push((p.name.clone(), p.ty.clone().unwrap().subst(pk, f)));
        }
        let mut ret = def.ret.clone().unwrap();
        if !def.params[k + 1..].iter().any(|p| p.name == *pk) {
            ret = ret.subst(pk, f);
        }
        pis(&bs, ret)
    };
    if typed_params {
        let mut ihs: Vec<(usize, String)> = Vec::new();
        for (s, p) in &hole.path {
            let sn = match s {
                Expr::Var(n) | Expr::QVar(_, n) => n,
                _ => continue,
            };
            let k = match def.params.iter().position(|q| &q.name == sn) {
                Some(k) => k,
                None => continue,
            };
            if def.params[k].qty == '-' || !prefix_ok(k) {
                continue;
            }
            let mut vs = Vec::new();
            inner_vars(p, true, &mut vs);
            let ph = def.params[k].ty.as_ref().unwrap().head_name().map(|s| s.to_string());
            for x in vs {
                if let Some(t) = ctx_ty(&x) {
                    if t.head_name().map(|s| s.to_string()) == ph && !ihs.contains(&(k, x.clone())) {
                        ihs.push((k, x.clone()));
                    }
                }
            }
        }
        for (k, x) in ihs {
            let ty = ih_type(k, &v(&x));
            let meta = IHMeta {
                def: def_print.clone(),
                prefix: def.params[..k].iter().map(|p| p.name.clone()).collect(),
                field: FieldRef::Name(x.clone()),
            };
            b.entries.push(Entry {
                kind: EKind::IH(meta),
                name: format!("%ih{}", b.entries.len()),
                print: None,
                ty,
                ty_file: hf,
                allow_locals: true,
                searchable: true,
                root_only: false,
            });
        }
    }

    // -- case splits -----------------------------------------------------------------
    if hole.stmt {
        let mut splittable: Vec<(String, Key, Vec<Expr>)> = Vec::new();
        for (n, t) in &hole.ctx {
            if let Some(p) = def.params.iter().find(|p| &p.name == n) {
                if p.qty == '-' || p.qty == '~' {
                    continue;
                }
            }
            let (hn, targs) = match t {
                Expr::Var(h) => (h.clone(), vec![]),
                Expr::TApp(h, a) => (h.clone(), a.clone()),
                _ => continue,
            };
            if let Some(k) = w.resolve(hf, &hn, false) {
                if k.kind == 'T' && b.key_index.contains_key(&k) {
                    let d = w.data(&k).unwrap();
                    if d.params.len() == targs.len() {
                        splittable.push((n.clone(), k, targs));
                    }
                }
            }
        }
        let mut combos: Vec<Vec<usize>> = (0..splittable.len()).map(|i| vec![i]).collect();
        if opts.pairs && splittable.len() <= 3 {
            for i in 0..splittable.len() {
                for j in i + 1..splittable.len() {
                    combos.push(vec![i, j]);
                }
            }
        }
        for combo in combos {
            match split_entry(w, hole, &splittable, &combo, typed_params, &ih_type, &prefix_ok) {
                Ok((ty, meta)) => {
                    b.entries.push(Entry {
                        kind: EKind::Split(meta),
                        name: format!("%split{}", b.entries.len()),
                        print: None,
                        ty,
                        ty_file: hf,
                        allow_locals: true,
                        searchable: true,
                        root_only: true,
                    });
                }
                Err(e) => b.notes.push(format!("no case split: {}", e)),
            }
        }
    }

    // -- compile -------------------------------------------------------------------------
    b.shapes = b.entries.iter().map(|e| shape_of(&e.ty)).collect();
    let n = b.entries.len();
    b.k.rules = (0..n).map(|_| None).collect();
    b.k.ctor_params = b
        .entries
        .iter()
        .map(|e| match &e.kind {
            EKind::Ctor(_, np) => Some(*np as u32),
            _ => None,
        })
        .collect();
    let mut inputs = Vec::new();
    for i in 0..n {
        let e = b.entries[i].clone();
        let mut cx = Cx { file: e.ty_file, allow_locals: e.allow_locals, blocks: vec![] };
        match b.compile_type(&mut cx, &e.ty) {
            Ok(t) => inputs.push(t),
            Err(err) => {
                match &e.kind {
                    EKind::Local(nm) => return Err(format!("the type of {} is outside the fragment: {}", nm, err)),
                    EKind::IH(_) | EKind::Split(_) => b.notes.push(format!("dropped an induction entry: {}", err)),
                    _ => {}
                }
                b.entries[i].searchable = false;
                let mut cx = Cx { file: BASE, allow_locals: false, blocks: vec![] };
                inputs.push(b.compile_type(&mut cx, &v("%ph")).unwrap());
                b.shapes[i] = shape0();
            }
        }
    }
    for i in 0..n {
        if let EKind::Def(k) = b.entries[i].kind.clone() {
            if b.entries[i].searchable || true {
                match b.rules_for(&k) {
                    Ok(ct) => b.k.rules[i] = Some(Rc::new(ct)),
                    Err(_) => {}
                }
            }
        }
    }
    let mut cx = Cx { file: hf, allow_locals: true, blocks: vec![] };
    let goal = b.compile_app(&mut cx, &hole.goal, vec![]).map_err(|e| format!("the goal is outside the fragment: {}", e))?;
    let root_names: Vec<String> = b.entries.iter().map(|e| e.name.clone()).collect();
    let goal_m = b.k.new_mvar(root_names, Some(goal));
    let root_ty = Rc::new(TypeMVar { inputs, output: goal_m });
    let root = b.k.new_mvar(vec![], None);
    let searchable = b.entries.iter().map(|e| e.searchable).collect();
    let root_only = b.entries.iter().map(|e| e.root_only).collect();
    let _ = b.hole_file;
    let search = Search {
        k: b.k,
        cons: vec![],
        root,
        root_ty,
        searchable,
        root_only,
        capacity: 0,
        deadline: Instant::now(),
        max_mem: opts.max_mem,
        aborted: None,
        nodes: 0,
        trace: std::env::var_os("CB_TRACE").is_some(),
    };
    Ok(Problem { search, entries: b.entries, notes: b.notes })
}

#[allow(clippy::type_complexity)]
fn split_entry(
    w: &World,
    hole: &HoleInfo,
    splittable: &[(String, Key, Vec<Expr>)],
    combo: &[usize],
    typed_params: bool,
    ih_type: &dyn Fn(usize, &Expr) -> Expr,
    prefix_ok: &dyn Fn(usize) -> bool,
) -> R<(Expr, SplitMeta)> {
    let hf = hole.file;
    let def = hole.def;
    // constructor lists
    let mut ctor_lists = Vec::new();
    for &i in combo {
        let (_, k, _) = &splittable[i];
        let d = w.data(k).ok_or("no datatype")?;
        ctor_lists.push(d.ctors.len());
    }
    let mut combos: Vec<Vec<usize>> = vec![vec![]];
    for &nc in &ctor_lists {
        let mut next = Vec::new();
        for c in &combos {
            for j in 0..nc {
                let mut c2 = c.clone();
                c2.push(j);
                next.push(c2);
            }
        }
        combos = next;
    }
    if combos.len() > 16 {
        return Err("too many cases".into());
    }
    let vars: Vec<String> = combo.iter().map(|&i| splittable[i].0.clone()).collect();
    let mut case_types = Vec::new();
    let mut metas = Vec::new();
    for choice in &combos {
        let mut used: HashSet<String> = hole.ctx.iter().map(|(n, _)| n.clone()).collect();
        for p in &def.params {
            used.insert(p.name.clone());
        }
        let mut binders: Vec<(String, Expr)> = Vec::new();
        let mut bmeta: Vec<BinderMeta> = Vec::new();
        let mut pats = Vec::new();
        let mut substs: Vec<(String, Expr)> = Vec::new();
        let mut ihs: Vec<(String, Expr, IHMeta)> = Vec::new();
        for (pos, (&si, &cj)) in combo.iter().zip(choice.iter()).enumerate() {
            let (x, k, targs) = &splittable[si];
            let d = w.data(k).unwrap();
            let c = &d.ctors[cj];
            let ck = Key { file: k.file, kind: 'C', name: c.name.clone() };
            let cprint = w.surface(hf, &ck).ok_or("constructor not nameable here")?;
            let is_nat = k.file == BASE && k.name == "Nat";
            let kind = if is_nat && c.name == "Zero" {
                PatKind::Zero
            } else if is_nat && c.name == "Succ" {
                PatKind::Succ
            } else {
                PatKind::Other
            };
            // datatype params := type args, qualified in the datatype's file
            let pnames: Vec<String> = d.params.iter().map(|p| p.name.clone()).collect();
            let mut field_idx = Vec::new();
            let mut renames: Vec<(String, Expr)> = Vec::new();
            for (fname, fty) in &c.fields {
                let base = if matches!(kind, PatKind::Succ) {
                    if x.len() == 1 {
                        format!("{}p", x)
                    } else {
                        "p".to_string()
                    }
                } else {
                    fname.chars().next().unwrap_or('x').to_string()
                };
                let bname = uniq(&base, &mut used);
                let mut bound = pnames.clone();
                bound.extend(c.fields.iter().map(|(f, _)| f.clone()));
                let mut t = w.qualify(k.file, fty, &bound);
                for (pn, ta) in pnames.iter().zip(targs.iter()) {
                    t = t.subst(pn, &w.qualify(hf, ta, &hole.ctx.iter().map(|(n, _)| n.clone()).collect::<Vec<_>>()));
                }
                for (from, to) in &renames {
                    t = t.subst(from, to);
                }
                renames.push((fname.clone(), v(&bname)));
                field_idx.push(binders.len());
                // recursive field?
                let recursive = fty.head_name().and_then(|h| w.resolve(k.file, h, false)).as_ref() == Some(k);
                binders.push((bname.clone(), t));
                bmeta.push(BinderMeta { name: bname.clone(), kind: BinderKind::Field });
                if recursive && pos == 0 && typed_params {
                    if let Some(kp) = def.params.iter().position(|p| &p.name == x) {
                        if def.params[kp].qty != '-' && prefix_ok(kp) {
                            let ih_t = ih_type(kp, &v(&bname));
                            let meta = IHMeta {
                                def: def.name.clone(),
                                prefix: def.params[..kp].iter().map(|p| p.name.clone()).collect(),
                                field: FieldRef::Binder(binders.len() - 1),
                            };
                            ihs.push((format!("%ih_{}", bname), ih_t, meta));
                        }
                    }
                }
            }
            let cexpr = Expr::Ctor(ck.encode(), c.fields.iter().zip(field_idx.iter()).map(|(_, &bi)| v(&binders[bi].0)).collect());
            substs.push((x.clone(), cexpr));
            pats.push(PatMeta { ctor: cprint, kind, fields: field_idx });
        }
        for (n, t, m) in ihs {
            binders.push((n.clone(), t));
            bmeta.push(BinderMeta { name: n, kind: BinderKind::IH(m) });
        }
        // rebound locals: those whose types mention a split variable (or a rebound one)
        let mut changed: Vec<String> = vars.clone();
        for (n, t) in &hole.ctx {
            if vars.contains(n) {
                continue;
            }
            if changed.iter().any(|c| t.mentions(c)) {
                let mut t2 = t.clone();
                for (x, ce) in &substs {
                    t2 = t2.subst(x, ce);
                }
                binders.push((n.clone(), t2));
                bmeta.push(BinderMeta { name: n.clone(), kind: BinderKind::Rebound });
                changed.push(n.clone());
            }
        }
        let mut out = hole.goal.clone();
        for (x, ce) in &substs {
            out = out.subst(x, ce);
        }
        case_types.push((format!("%case{}", case_types.len()), pis(&binders, out)));
        metas.push(CaseMeta { pats, binders: bmeta });
    }
    Ok((pis(&case_types, hole.goal.clone()), SplitMeta { vars, cases: metas }))
}
