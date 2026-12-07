//! The iterative deepening depth-first search of Canonical-min (Chase Norman,
//! MIT), ported to Rust: `domain`, `next`, `dfs` and `iddfs`.

use crate::kernel::*;
use std::rc::Rc;
use std::time::Instant;

pub struct Search {
    pub k: Kernel,
    pub cons: Vec<Vec<Constraint>>,
    pub root: MVarId,
    pub root_ty: Rc<TypeMVar>,
    /// per index of the global block: may it head a term, and only at the root?
    pub searchable: Vec<bool>,
    pub root_only: Vec<bool>,
    pub capacity: usize,
    pub deadline: Instant,
    pub max_mem: usize,
    pub aborted: Option<String>,
    pub nodes: u64,
    /// print the first steps of the search (CB_TRACE)
    pub trace: bool,
}

pub struct Candidate {
    pub assn: Assignment,
    pub cs: Vec<Constraint>,
    pub infos: Vec<MInfo>,
}

impl Search {
    fn run_constraints(&self, m: MVarId) -> Option<Vec<Constraint>> {
        let mut out = Vec::new();
        for c in &self.cons[m] {
            if !self.k.run(&c.judg, &mut out) {
                return None;
            }
        }
        Some(out)
    }

    /// The valid head assignments of `m`, each with the constraints its
    /// assignment leaves; new argument metavariables get ids from `pos`.
    fn domain(&mut self, m: MVarId, pos: usize) -> Vec<Candidate> {
        let mut result = Vec::new();
        let lctx = self.k.info[m].lctx.clone();
        let mut cur = lctx.clone();
        let mut d: u32 = 0;
        while let Some(node) = cur {
            let bt = node.ty.clone();
            let is_root = Rc::ptr_eq(&bt, &self.root_ty);
            for (idx, ht) in bt.inputs.iter().enumerate() {
                if is_root && (!self.searchable[idx] || (self.root_only[idx] && m != self.root)) {
                    continue;
                }
                if pos + ht.inputs.len() > self.capacity {
                    continue;
                }
                let infos: Vec<MInfo> = ht
                    .inputs
                    .iter()
                    .map(|inp| MInfo {
                        lctx: if inp.inputs.is_empty() { lctx.clone() } else { lctx_cons(inp.clone(), &lctx) },
                        names: self.k.info[inp.output].names.clone(),
                    })
                    .collect();
                for (k, inf) in infos.iter().enumerate() {
                    self.k.info[pos + k] = inf.clone();
                }
                let args: Vec<MVarId> = (pos..pos + ht.inputs.len()).collect();
                let assn = Assignment { debruijn: d, index: idx as u32, args: Rc::from(args) };
                self.k.assign[m] = Some(assn.clone());
                if let Some(cs) = self.run_constraints(m) {
                    result.push(Candidate { assn, cs, infos });
                }
            }
            d += 1;
            cur = node.next.clone();
        }
        self.k.assign[m] = None;
        result
    }

    /// Picks the next metavariable to refine: the rightmost one, unless an
    /// earlier one has a rigid constraint; estimates the remaining entropy.
    fn next(&mut self, m: MVarId) -> (Option<(MVarId, bool)>, f64) {
        if let Some(a) = self.k.assign[m].clone() {
            let mut fst: Option<(MVarId, bool)> = None;
            let mut e = 1.0;
            for &s in a.args.iter() {
                let (snd, e2) = self.next(s);
                let gt = match (&fst, &snd) {
                    (Some(_), None) => true,
                    (Some((_, a)), Some((_, b))) => *a && !*b,
                    _ => false,
                };
                if !gt {
                    fst = snd;
                }
                e *= e2;
            }
            (fst, e)
        } else {
            self.k.assign[m] = Some(Assignment::dummy());
            let rigid = self.run_constraints(m).is_none();
            self.k.assign[m] = None;
            (Some((m, rigid)), if rigid { 1.0 } else { 5.0 })
        }
    }

    fn step(&mut self) -> bool {
        self.nodes += 1;
        if self.nodes % 64 == 0 {
            if Instant::now() > self.deadline {
                self.aborted = Some("timeout".into());
            } else if crate::alloc::allocated() > self.max_mem {
                self.aborted = Some("memory bound".into());
            }
        }
        self.aborted.is_some()
    }

    /// Returns true to stop the whole search.
    fn dfs(&mut self, entropy: f64, pos: usize, cb: &mut dyn FnMut(&Search) -> bool) -> bool {
        if self.step() {
            return true;
        }
        let (sel, predicted) = self.next(self.root);
        let m = match sel {
            None => return cb(self),
            Some((m, _)) => m,
        };
        if entropy < predicted {
            return false;
        }
        let domain = self.domain(m, pos);
        let n = domain.len() as f64;
        if self.trace && self.nodes < 200 {
            let hs: Vec<String> = domain.iter().map(|c| format!("{}:{}", c.assn.debruijn, c.assn.index)).collect();
            eprintln!("dfs m={} ent={:.1} pred={} domain=[{}]", m, entropy, predicted, hs.join(" "));
        }
        for c in domain {
            for (k, inf) in c.infos.iter().enumerate() {
                self.k.info[pos + k] = inf.clone();
            }
            self.k.assign[m] = Some(c.assn.clone());
            for x in &c.cs {
                self.cons[x.stuck].push(x.clone());
            }
            let stop = self.dfs(entropy / n, pos + c.assn.args.len(), cb);
            for x in &c.cs {
                self.cons[x.stuck].pop();
            }
            if stop {
                self.k.assign[m] = None;
                return true;
            }
        }
        self.k.assign[m] = None;
        false
    }

    fn extend(&mut self, size: usize) {
        self.capacity += size;
        while self.k.assign.len() < self.capacity {
            self.k.new_mvar(vec![], None);
        }
        while self.cons.len() < self.capacity {
            self.cons.push(Vec::new());
        }
    }

    /// Sets up the root judgment: the root metavariable, checked against the
    /// problem's type. Must run before any other judgment, so that the
    /// global block gets the identifier 0.
    pub fn init(&mut self) -> bool {
        let root_names: Vec<String> = self.k.info[self.root_ty.output].names.as_ref().clone();
        self.k.info[self.root].names = Rc::new(root_names);
        self.k.info[self.root].lctx = lctx_cons(self.root_ty.clone(), &None);
        while self.cons.len() < self.k.assign.len() {
            self.cons.push(Vec::new());
        }
        let j = Rc::new(Judg::Check(Term { mvar: self.root, es: None }, Typ { ty: self.root_ty.clone(), es: None }, None));
        let mut out = Vec::new();
        if !self.k.run(&j, &mut out) {
            return false;
        }
        for c in out {
            self.cons[c.stuck].push(c);
        }
        true
    }

    /// Iterative deepening: entropy starts at 1000 and triples, the term size
    /// grows by 5 metavariables per iteration.
    pub fn iddfs(&mut self, max_iters: usize, cb: &mut dyn FnMut(&Search) -> bool) {
        self.capacity = self.k.assign.len();
        let start = self.capacity;
        let mut entropy = 1000.0;
        for _ in 0..max_iters {
            self.extend(5);
            if self.dfs(entropy, start, cb) {
                return;
            }
            entropy *= 3.0;
        }
        if self.aborted.is_none() {
            self.aborted = Some("depth limit".into());
        }
    }
}
