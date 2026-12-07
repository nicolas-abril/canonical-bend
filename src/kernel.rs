//! The type checker of Canonical-min (Chase Norman, MIT), ported to Rust.
//!
//! Terms are η-long and β-normal: a metavariable (`MVar`) is a block of
//! bindings, a head and a spine of argument metavariables. Types are
//! telescopes (`TypeMVar`): an array of input types and an output term whose
//! bindings are the inputs. Terms are paired with an explicit substitution
//! (`Es`), a persistent list of blocks of variables or terms.
//!
//! Canonical-min turns the checker into a solver with the continuation monad:
//! reading an unassigned metavariable suspends the rest of the judgment as a
//! constraint on it. Here a suspended judgment is stored as data (`Judg`) and
//! re-run from its start when the metavariable is assigned, which explores the
//! same states (judgments are split at the same points: every argument of
//! `WHNF.eq` and of `check` is its own judgment, and the output equation of
//! `check` is a judgment of its own).
//!
//! Extension over Canonical-min: global constants may carry a case tree (the
//! compiled `match` of a Bend def), used by the equality judgment to unfold a
//! def applied to constructors (δ/ι-reduction), and constructor parameters are
//! irrelevant to equality.

use std::cell::Cell;
use std::rc::Rc;

pub type MVarId = usize;

pub const GLOBAL_BLOCK: u64 = 0;
pub const DUMMY_BLOCK: u64 = u64::MAX;
const DUMMY: u32 = u32::MAX;

pub struct TypeMVar {
    pub inputs: Vec<Rc<TypeMVar>>,
    pub output: MVarId,
}

#[derive(Clone)]
pub struct LNode {
    pub ty: Rc<TypeMVar>,
    pub next: LCtx,
}
pub type LCtx = Option<Rc<LNode>>;

pub fn lctx_cons(ty: Rc<TypeMVar>, next: &LCtx) -> LCtx {
    Some(Rc::new(LNode { ty, next: next.clone() }))
}

#[derive(Clone)]
pub struct MInfo {
    pub lctx: LCtx,
    pub names: Rc<Vec<String>>,
}

#[derive(Clone)]
pub struct Assignment {
    pub debruijn: u32,
    pub index: u32,
    pub args: Rc<[MVarId]>,
}

impl Assignment {
    pub fn dummy() -> Self {
        Assignment { debruijn: DUMMY, index: 0, args: Rc::from(Vec::new()) }
    }
    pub fn is_dummy(&self) -> bool {
        self.debruijn == DUMMY
    }
}

#[derive(Clone)]
pub struct Types {
    pub parent: Rc<TypeMVar>,
    pub es: Es,
}

#[derive(Clone)]
pub struct Terms {
    pub mvars: Rc<[MVarId]>,
    pub es: Es,
}

impl Terms {
    pub fn get(&self, i: usize) -> Term {
        Term { mvar: self.mvars[i], es: self.es.clone() }
    }
}

#[derive(Clone)]
pub enum Block {
    Vars(u64, Option<Types>),
    Terms(Terms),
    List(Rc<Vec<Term>>),
}

pub struct EsNode {
    pub block: Block,
    pub next: Es,
}
pub type Es = Option<Rc<EsNode>>;

pub fn es_cons(b: Block, next: &Es) -> Es {
    Some(Rc::new(EsNode { block: b, next: next.clone() }))
}

fn es_get(es: &Es, mut d: u32) -> Option<&Block> {
    let mut cur = es.as_ref();
    while let Some(n) = cur {
        if d == 0 {
            return Some(&n.block);
        }
        d -= 1;
        cur = n.next.as_ref();
    }
    None
}

#[derive(Clone)]
pub struct Term {
    pub mvar: MVarId,
    pub es: Es,
}

#[derive(Clone)]
pub struct Typ {
    pub ty: Rc<TypeMVar>,
    pub es: Es,
}

pub struct Whnf {
    pub head: (u64, u32),
    pub ty: Option<Typ>,
    pub args: Terms,
}

pub enum Judg {
    EqT(Term, Term),
    EqA(Term, Block, Term, Block),
    /// the block of fresh variables, once created (a re-run reuses it)
    Check(Term, Typ, Option<Block>),
}

#[derive(Clone)]
pub struct Constraint {
    pub judg: Rc<Judg>,
    pub stuck: MVarId,
}

pub enum Stop {
    Stuck(MVarId),
    Fail,
}

/// A compiled `match`: slots start as the def's arguments; a switch on a
/// slot appends the constructor's fields as new slots.
pub enum CaseTree {
    Leaf(MVarId),
    Switch(usize, Vec<(u32, CaseTree)>),
    Fail,
}

pub struct Kernel {
    pub assign: Vec<Option<Assignment>>,
    pub info: Vec<MInfo>,
    /// by index in the global block
    pub rules: Vec<Option<Rc<CaseTree>>>,
    pub ctor_params: Vec<Option<u32>>,
    pub es_g: Es,
    fresh: Cell<u64>,
    fuel: Cell<u64>,
    pub fuel_per_judgment: u64,
}

impl Kernel {
    pub fn new() -> Self {
        Kernel {
            assign: Vec::new(),
            info: Vec::new(),
            rules: Vec::new(),
            ctor_params: Vec::new(),
            es_g: es_cons(Block::Vars(GLOBAL_BLOCK, None), &None),
            fresh: Cell::new(0),
            fuel: Cell::new(0),
            fuel_per_judgment: 200_000,
        }
    }

    pub fn new_mvar(&mut self, names: Vec<String>, assn: Option<Assignment>) -> MVarId {
        let id = self.assign.len();
        self.assign.push(assn);
        self.info.push(MInfo { lctx: None, names: Rc::new(names) });
        id
    }

    pub fn fresh(&self, ty: Option<&Typ>) -> Block {
        let n = self.fresh.get();
        self.fresh.set(n + 1);
        let types = ty.map(|t| Types {
            parent: t.ty.clone(),
            es: if t.ty.inputs.is_empty() { t.es.clone() } else { es_cons(Block::Vars(n, None), &t.es) },
        });
        Block::Vars(n, types)
    }

    /// `Term.apply`: β-reduces (through blocks of terms) to weak head normal
    /// form; with `reduce`, also unfolds defs by their case trees.
    pub fn apply(&self, t: &Term, args: &Block, reduce: bool) -> Result<Whnf, Stop> {
        let f = self.fuel.get();
        if f == 0 {
            return Err(Stop::Fail);
        }
        self.fuel.set(f - 1);
        let es = if self.info[t.mvar].names.is_empty() { t.es.clone() } else { es_cons(args.clone(), &t.es) };
        let a = match &self.assign[t.mvar] {
            Some(a) => a,
            None => return Err(Stop::Stuck(t.mvar)),
        };
        if a.is_dummy() {
            return Ok(Whnf { head: (DUMMY_BLOCK, 0), ty: None, args: Terms { mvars: Rc::from(Vec::new()), es } });
        }
        let args_t = Terms { mvars: a.args.clone(), es: es.clone() };
        let idx = a.index;
        match es_get(&es, a.debruijn) {
            Some(Block::Vars(id, types)) => {
                let ty = types.as_ref().map(|ts| Typ { ty: ts.parent.inputs[idx as usize].clone(), es: ts.es.clone() });
                let w = Whnf { head: (*id, idx), ty, args: args_t };
                if reduce && *id == GLOBAL_BLOCK {
                    if let Some(Some(ct)) = self.rules.get(idx as usize) {
                        let ct = ct.clone();
                        let mut slots: Vec<Term> = (0..w.args.mvars.len()).map(|i| w.args.get(i)).collect();
                        return self.eval(&ct, &mut slots, w);
                    }
                }
                Ok(w)
            }
            Some(Block::Terms(ts)) => {
                let t2 = ts.get(idx as usize);
                self.apply(&t2, &Block::Terms(args_t), reduce)
            }
            Some(Block::List(v)) => {
                let t2 = v[idx as usize].clone();
                self.apply(&t2, &Block::Terms(args_t), reduce)
            }
            None => Err(Stop::Fail),
        }
    }

    fn eval(&self, ct: &CaseTree, slots: &mut Vec<Term>, w: Whnf) -> Result<Whnf, Stop> {
        match ct {
            CaseTree::Fail => Ok(w),
            CaseTree::Leaf(rhs) => {
                let t = Term { mvar: *rhs, es: self.es_g.clone() };
                self.apply(&t, &Block::List(Rc::new(slots.clone())), true)
            }
            CaseTree::Switch(s, branches) => {
                let empty = Block::Vars(DUMMY_BLOCK - 1, None);
                let sw = self.apply(&slots[*s], &empty, true)?;
                if sw.head.0 != GLOBAL_BLOCK {
                    return Ok(w);
                }
                for (c, sub) in branches {
                    if *c == sw.head.1 {
                        let np = self.ctor_params.get(*c as usize).copied().flatten().unwrap_or(0) as usize;
                        for i in np..sw.args.mvars.len() {
                            slots.push(sw.args.get(i));
                        }
                        return self.eval(sub, slots, w);
                    }
                }
                Ok(w)
            }
        }
    }

    /// Runs a judgment; pushes the constraints it gets stuck on. False when
    /// the judgment fails.
    pub fn run(&self, j: &Rc<Judg>, out: &mut Vec<Constraint>) -> bool {
        self.fuel.set(self.fuel_per_judgment);
        self.run_inner(j, out)
    }

    fn run_inner(&self, j: &Rc<Judg>, out: &mut Vec<Constraint>) -> bool {
        match &**j {
            Judg::EqT(a, b) => {
                let v = self.fresh(None);
                let jj = Rc::new(Judg::EqA(a.clone(), v.clone(), b.clone(), v.clone()));
                self.eqa(&jj, a, &v, b, &v, out)
            }
            Judg::EqA(a, ba, b, bb) => self.eqa(j, a, ba, b, bb, out),
            Judg::Check(t, ty, vars) => self.check(t, ty, vars.clone(), out),
        }
    }

    fn eqa(&self, j: &Rc<Judg>, a: &Term, ba: &Block, b: &Term, bb: &Block, out: &mut Vec<Constraint>) -> bool {
        let w1 = match self.apply(a, ba, true) {
            Ok(w) => w,
            Err(Stop::Stuck(m)) => {
                out.push(Constraint { judg: j.clone(), stuck: m });
                return true;
            }
            Err(Stop::Fail) => return false,
        };
        let w2 = match self.apply(b, bb, true) {
            Ok(w) => w,
            Err(Stop::Stuck(m)) => {
                out.push(Constraint { judg: j.clone(), stuck: m });
                return true;
            }
            Err(Stop::Fail) => return false,
        };
        self.whnf_eq(&w1, &w2, out)
    }

    fn whnf_eq(&self, w1: &Whnf, w2: &Whnf, out: &mut Vec<Constraint>) -> bool {
        if w1.head != w2.head || w1.args.mvars.len() != w2.args.mvars.len() {
            return false;
        }
        let start = if w1.head.0 == GLOBAL_BLOCK {
            self.ctor_params.get(w1.head.1 as usize).copied().flatten().unwrap_or(0) as usize
        } else {
            0
        };
        for i in start..w1.args.mvars.len() {
            let j = Rc::new(Judg::EqT(w1.args.get(i), w2.args.get(i)));
            if !self.run_inner(&j, out) {
                return false;
            }
        }
        true
    }

    fn check(&self, t: &Term, ty: &Typ, vars: Option<Block>, out: &mut Vec<Constraint>) -> bool {
        let vars = vars.unwrap_or_else(|| self.fresh(Some(ty)));
        let w = match self.apply(t, &vars, false) {
            Ok(w) => w,
            Err(Stop::Stuck(m)) => {
                out.push(Constraint { judg: Rc::new(Judg::Check(t.clone(), ty.clone(), Some(vars))), stuck: m });
                return true;
            }
            Err(Stop::Fail) => return false,
        };
        let ht = match w.ty {
            Some(h) => h,
            None => return w.head.0 == DUMMY_BLOCK,
        };
        if ht.ty.inputs.len() != w.args.mvars.len() {
            return false;
        }
        let args_block = Block::Terms(w.args.clone());
        let inputs_es = if ht.ty.inputs.is_empty() { ht.es.clone() } else { es_cons(args_block.clone(), &ht.es) };
        for i in 0..w.args.mvars.len() {
            let jj = Rc::new(Judg::Check(w.args.get(i), Typ { ty: ht.ty.inputs[i].clone(), es: inputs_es.clone() }, None));
            if !self.run_inner(&jj, out) {
                return false;
            }
        }
        let jo = Rc::new(Judg::EqA(
            Term { mvar: ht.ty.output, es: ht.es.clone() },
            args_block,
            Term { mvar: ty.ty.output, es: ty.es.clone() },
            vars,
        ));
        self.run_inner(&jo, out)
    }
}
