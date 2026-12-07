//! Loading a Bend 3 file with its imports (and Base), and resolving names.

use crate::syntax::*;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

pub struct FileMod {
    pub path: PathBuf,
    pub text: String,
    pub module: Module,
    /// (alias, file index); alias None imports names unqualified
    pub imports: Vec<(Option<String>, usize)>,
    datas: HashMap<String, usize>,
    defs: HashMap<String, usize>,
    ctors: HashMap<String, (usize, usize)>,
}

pub const BASE: usize = 0;

pub struct World {
    pub files: Vec<FileMod>,
}

/// A global item: (file, kind, name). Kind: 'T' datatype, 'D' def, 'C' ctor.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Key {
    pub file: usize,
    pub kind: char,
    pub name: String,
}

impl Key {
    pub fn encode(&self) -> String {
        format!("%g:{}:{}:{}", self.kind, self.file, self.name)
    }
    pub fn decode(s: &str) -> Option<Key> {
        let rest = s.strip_prefix("%g:")?;
        let mut it = rest.splitn(3, ':');
        let kind = it.next()?.chars().next()?;
        let file = it.next()?.parse().ok()?;
        let name = it.next()?.to_string();
        Some(Key { file, kind, name })
    }
}

impl FileMod {
    fn new(path: PathBuf, text: String) -> FileMod {
        let module = parse_module(&text);
        let mut datas = HashMap::new();
        let mut defs = HashMap::new();
        let mut ctors = HashMap::new();
        for (i, d) in module.datas.iter().enumerate() {
            datas.entry(d.name.clone()).or_insert(i);
            for (j, c) in d.ctors.iter().enumerate() {
                ctors.entry(c.name.clone()).or_insert((i, j));
            }
        }
        for (i, d) in module.defs.iter().enumerate() {
            defs.entry(d.name.clone()).or_insert(i);
        }
        FileMod { path, text, module, imports: vec![], datas, defs, ctors }
    }
}

impl World {
    pub fn load(main: &Path, base: &Path) -> Result<World, String> {
        let base_text = std::fs::read_to_string(base).map_err(|e| format!("cannot read Base at {}: {}", base.display(), e))?;
        let mut w = World { files: vec![FileMod::new(base.to_path_buf(), base_text)] };
        w.load_file(main)?;
        Ok(w)
    }

    fn load_file(&mut self, path: &Path) -> Result<usize, String> {
        let canon = std::fs::canonicalize(path).map_err(|e| format!("cannot open {}: {}", path.display(), e))?;
        if let Some(i) = self.files.iter().position(|f| f.path == canon) {
            return Ok(i);
        }
        let text = std::fs::read_to_string(&canon).map_err(|e| format!("cannot read {}: {}", canon.display(), e))?;
        let idx = self.files.len();
        self.files.push(FileMod::new(canon.clone(), text));
        let imports = self.files[idx].module.imports.clone();
        let dir = canon.parent().unwrap_or(Path::new(".")).to_path_buf();
        let mut resolved = Vec::new();
        for imp in imports {
            if imp.path == "Base" {
                continue;
            }
            if !(imp.path.starts_with("./") || imp.path.starts_with("../")) {
                return Err(format!("unsupported import {} in {}", imp.path, canon.display()));
            }
            let j = self.load_file(&dir.join(&imp.path))?;
            resolved.push((imp.alias.clone(), j));
        }
        self.files[idx].imports = resolved;
        Ok(idx)
    }

    /// Files a file depends on, dependencies first (excluding Base).
    pub fn dep_order(&self, root: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let mut seen = vec![false; self.files.len()];
        fn go(w: &World, f: usize, seen: &mut Vec<bool>, out: &mut Vec<usize>) {
            if seen[f] {
                return;
            }
            seen[f] = true;
            for (_, g) in &w.files[f].imports {
                go(w, *g, seen, out);
            }
            out.push(f);
        }
        go(self, root, &mut seen, &mut out);
        out
    }

    fn has(&self, f: usize, name: &str, ctor: bool) -> Option<Key> {
        let fm = &self.files[f];
        if ctor {
            if fm.ctors.contains_key(name) {
                return Some(Key { file: f, kind: 'C', name: name.to_string() });
            }
        } else if fm.datas.contains_key(name) {
            return Some(Key { file: f, kind: 'T', name: name.to_string() });
        } else if fm.defs.contains_key(name) {
            return Some(Key { file: f, kind: 'D', name: name.to_string() });
        }
        None
    }

    /// Resolves a surface name in file `f`.
    pub fn resolve(&self, f: usize, name: &str, ctor: bool) -> Option<Key> {
        if let Some(k) = Key::decode(name) {
            return Some(k);
        }
        if let Some(k) = self.has(f, name, ctor) {
            return Some(k);
        }
        for (alias, g) in &self.files[f].imports {
            match alias {
                Some(a) => {
                    if let Some(rest) = name.strip_prefix(a.as_str()).and_then(|r| r.strip_prefix('.')) {
                        if let Some(k) = self.has(*g, rest, ctor) {
                            return Some(k);
                        }
                    }
                }
                None => {
                    if let Some(k) = self.has(*g, name, ctor) {
                        return Some(k);
                    }
                }
            }
        }
        if f != BASE {
            return self.has(BASE, name, ctor);
        }
        None
    }

    /// The name of a key as written in file `f`, if `f` can name it.
    pub fn surface(&self, f: usize, k: &Key) -> Option<String> {
        if k.file == f || k.file == BASE {
            let ctor = k.kind == 'C';
            if self.resolve(f, &k.name, ctor).as_ref() == Some(k) {
                return Some(k.name.clone());
            }
        }
        for (alias, g) in &self.files[f].imports {
            if *g == k.file {
                return Some(match alias {
                    Some(a) => format!("{}.{}", a, k.name),
                    None => k.name.clone(),
                });
            }
        }
        None
    }

    pub fn data(&self, k: &Key) -> Option<&DataDecl> {
        let fm = &self.files[k.file];
        match k.kind {
            'T' => fm.datas.get(&k.name).map(|&i| &fm.module.datas[i]),
            'C' => fm.ctors.get(&k.name).map(|&(i, _)| &fm.module.datas[i]),
            _ => None,
        }
    }

    pub fn ctor(&self, k: &Key) -> Option<(&DataDecl, usize)> {
        let fm = &self.files[k.file];
        fm.ctors.get(&k.name).map(|&(i, j)| (&fm.module.datas[i], j))
    }

    pub fn def(&self, k: &Key) -> Option<&DefDecl> {
        let fm = &self.files[k.file];
        fm.defs.get(&k.name).map(|&i| &fm.module.defs[i])
    }

    /// Rewrites every global name in `e` (resolved in file `f`) to its key,
    /// leaving names in `bound` (and binders inside `e`) alone.
    pub fn qualify(&self, f: usize, e: &Expr, bound: &[String]) -> Expr {
        let mut b: Vec<String> = bound.to_vec();
        self.qual(f, e, &mut b)
    }

    fn qual(&self, f: usize, e: &Expr, b: &mut Vec<String>) -> Expr {
        use std::rc::Rc;
        let q = |w: &World, x: &Expr, b: &mut Vec<String>| w.qual(f, x, b);
        match e {
            Expr::Var(n) | Expr::QVar(_, n) => {
                if b.contains(n) || n.starts_with('%') {
                    return Expr::Var(n.clone());
                }
                match self.resolve(f, n, false) {
                    Some(k) => Expr::Var(k.encode()),
                    None => Expr::Var(n.clone()),
                }
            }
            Expr::TApp(n, a) => {
                let n2 = if b.contains(n) { n.clone() } else { self.resolve(f, n, false).map(|k| k.encode()).unwrap_or(n.clone()) };
                Expr::TApp(n2, a.iter().map(|x| q(self, x, b)).collect())
            }
            Expr::Ctor(n, a) => {
                let n2 = self.resolve(f, n, true).map(|k| k.encode()).unwrap_or(n.clone());
                Expr::Ctor(n2, a.iter().map(|x| q(self, x, b)).collect())
            }
            Expr::App(h, a) => Expr::App(Rc::new(q(self, h, b)), a.iter().map(|x| q(self, x, b)).collect()),
            Expr::NatAdd(k, x) => Expr::NatAdd(*k, Rc::new(q(self, x, b))),
            Expr::Lam(n, x) => {
                b.push(n.clone());
                let r = Expr::Lam(n.clone(), Rc::new(q(self, x, b)));
                b.pop();
                r
            }
            Expr::Pi(n, a, x) => {
                let a2 = q(self, a, b);
                b.push(n.clone());
                let r = Expr::Pi(n.clone(), Rc::new(a2), Rc::new(q(self, x, b)));
                b.pop();
                r
            }
            Expr::Equal(t, x, y) => Expr::Equal(Rc::new(q(self, t, b)), Rc::new(q(self, x, b)), Rc::new(q(self, y, b))),
            Expr::Ann(x, t) => Expr::Ann(Rc::new(q(self, x, b)), Rc::new(q(self, t, b))),
            Expr::Cons(x, y) => Expr::Cons(Rc::new(q(self, x, b)), Rc::new(q(self, y, b))),
            Expr::QMin(x, y) => Expr::QMin(Rc::new(q(self, x, b)), Rc::new(q(self, y, b))),
            _ => e.clone(),
        }
    }
}
