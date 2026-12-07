//! Prints a solution (the assignment tree under the root metavariable) as
//! Bend 3 surface syntax.

use crate::kernel::MVarId;
use crate::problem::*;
use crate::search::Search;

#[derive(Clone)]
enum BK {
    Plain,
    IH(IHMeta),
}

#[derive(Clone)]
struct PName {
    display: String,
    kind: BK,
}

pub struct Printer<'a> {
    s: &'a Search,
    entries: &'a [Entry],
    scope: Vec<Vec<PName>>,
    used: Vec<String>,
}

fn is_atomic(s: &str) -> bool {
    let mut depth = 0i32;
    for c in s.chars() {
        match c {
            '(' | '{' | '[' | '<' => depth += 1,
            ')' | '}' | ']' | '>' => depth -= 1,
            ' ' if depth == 0 => return false,
            _ => {}
        }
    }
    true
}

fn paren(s: String) -> String {
    if is_atomic(&s) {
        s
    } else {
        format!("({})", s)
    }
}

fn count_word(text: &str, w: &str) -> usize {
    let b = text.as_bytes();
    let mut n = 0;
    let mut i = 0;
    while let Some(p) = text[i..].find(w) {
        let s = i + p;
        let e = s + w.len();
        let ok_l = s == 0 || !(b[s - 1].is_ascii_alphanumeric() || b[s - 1] == b'_' || b[s - 1] == b'.');
        let ok_r = e >= b.len() || !(b[e].is_ascii_alphanumeric() || b[e] == b'_' || b[e] == b'.');
        if ok_l && ok_r {
            n += 1;
        }
        i = e;
    }
    n
}

impl<'a> Printer<'a> {
    pub fn new(s: &'a Search, entries: &'a [Entry]) -> Self {
        let used = entries
            .iter()
            .filter_map(|e| match &e.kind {
                EKind::Local(n) => Some(n.clone()),
                _ => None,
            })
            .collect();
        Printer { s, entries, scope: vec![], used }
    }

    fn fresh(&mut self, base: &str) -> String {
        let mut b: String = base.chars().filter(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
        if b.is_empty() || b == "_" || b.starts_with(|c: char| c.is_ascii_digit()) {
            b = "x".into();
        }
        let mut n = b.clone();
        let mut k = 2;
        while self.used.contains(&n) {
            n = format!("{}{}", b, k);
            k += 1;
        }
        n
    }

    /// The whole hole term. In statement position, lines after the first are
    /// indented by `indent` spaces.
    pub fn root(&mut self, stmt: bool, indent: usize) -> String {
        let m = self.s.root;
        if stmt {
            self.stmt_body(m, indent)
        } else {
            self.expr_body(m)
        }
    }

    fn assign(&self, m: MVarId) -> (u32, u32, Vec<MVarId>) {
        let a = self.s.k.assign[m].as_ref().expect("unassigned metavariable in a solution");
        (a.debruijn, a.index, a.args.to_vec())
    }

    /// A term in argument position: lambdas for its bindings, then its body.
    fn expr(&mut self, m: MVarId) -> String {
        let names = self.s.k.info[m].names.clone();
        if names.is_empty() {
            return self.expr_body(m);
        }
        let mut block = Vec::new();
        for n in names.iter() {
            let d = self.fresh(n);
            self.used.push(d.clone());
            block.push(PName { display: d, kind: BK::Plain });
        }
        let ds: Vec<String> = block.iter().map(|p| p.display.clone()).collect();
        self.scope.push(block);
        let body = self.expr_body(m);
        self.scope.pop();
        for _ in 0..ds.len() {
            self.used.pop();
        }
        let mut out = body;
        for d in ds.iter().rev() {
            out = format!("{} => {}", d, out);
        }
        out
    }

    fn head(&self, d: u32, i: u32) -> Result<&Entry, PName> {
        let d = d as usize;
        if d < self.scope.len() {
            let b = &self.scope[self.scope.len() - 1 - d];
            Err(b[i as usize].clone())
        } else {
            Ok(&self.entries[i as usize])
        }
    }

    fn args(&mut self, args: &[MVarId]) -> Vec<String> {
        args.iter().map(|&a| self.expr(a)).collect()
    }

    fn call(name: &str, args: Vec<String>) -> String {
        if args.is_empty() {
            name.to_string()
        } else {
            format!("{}({})", name, args.join(", "))
        }
    }

    fn ih_call(&mut self, ih: &IHMeta, field: String, args: &[MVarId]) -> String {
        let mut all: Vec<String> = ih.prefix.clone();
        all.push(field);
        all.extend(self.args(args));
        format!("{}({})", ih.def, all.join(", "))
    }

    fn expr_body(&mut self, m: MVarId) -> String {
        let (d, i, args) = self.assign(m);
        let e = match self.head(d, i) {
            Err(p) => {
                return match &p.kind {
                    BK::Plain => {
                        let a = self.args(&args);
                        Self::call(&p.display, a)
                    }
                    BK::IH(ih) => {
                        let f = match &ih.field {
                            FieldRef::Name(n) => n.clone(),
                            FieldRef::Binder(_) => unreachable!(),
                        };
                        self.ih_call(ih, f, &args)
                    }
                };
            }
            Ok(e) => e.clone(),
        };
        match &e.kind {
            EKind::Special(sp) => match sp {
                Special::Refl => "{==}".into(),
                Special::Equal => {
                    let a = self.args(&args);
                    format!("{{{} == {} : {}}}", a[1], a[2], a[0])
                }
                Special::Rw => {
                    let ev = self.expr(args[3]);
                    let p = self.motive(args[4]);
                    let body = self.expr_body_of(args[5]);
                    format!("(%{} : {}; {})", ev, p, body)
                }
                Special::Pi => {
                    let a = self.expr(args[0]);
                    let names = self.s.k.info[args[1]].names.clone();
                    let x = self.fresh(&names[0]);
                    self.used.push(x.clone());
                    self.scope.push(vec![PName { display: x.clone(), kind: BK::Plain }]);
                    let b = self.expr_body(args[1]);
                    self.scope.pop();
                    self.used.pop();
                    if count_word(&b, &x) > 0 {
                        format!("@{}:{} -> {}", x, a, b)
                    } else {
                        format!("{} -> {}", paren(a), b)
                    }
                }
                Special::Type => "Type".into(),
                Special::Quant => "Quant".into(),
                Special::Q(k) => format!("&{}", k),
                Special::QMin => {
                    let a = self.args(&args);
                    format!("{} <&> {}", a[0], a[1])
                }
                Special::Ph => "_".into(),
            },
            EKind::Data(_) => {
                let n = e.print.clone().unwrap_or_else(|| e.name.clone());
                let a = self.args(&args);
                if a.is_empty() {
                    n
                } else {
                    format!("{}<{}>", n, a.join(", "))
                }
            }
            EKind::Ctor(k, np) => {
                let n = e.print.clone().unwrap_or_else(|| e.name.clone());
                if k.file == crate::env::BASE && k.name == "Succ" {
                    // count a chain of Succs
                    let mut cnt = 1;
                    let mut cur = args[*np];
                    loop {
                        let (d2, i2, a2) = self.assign(cur);
                        match self.head(d2, i2) {
                            Ok(e2) => match &e2.kind {
                                EKind::Ctor(k2, _) if k2.file == crate::env::BASE && k2.name == "Succ" => {
                                    cnt += 1;
                                    cur = a2[0];
                                    continue;
                                }
                                EKind::Ctor(k2, _) if k2.file == crate::env::BASE && k2.name == "Zero" => {
                                    return format!("{}n", cnt);
                                }
                                _ => {}
                            },
                            Err(_) => {}
                        }
                        break;
                    }
                    let inner = self.expr(cur);
                    return format!("{}n+{}", cnt, paren(inner));
                }
                if k.file == crate::env::BASE && k.name == "Zero" {
                    return "0n".into();
                }
                let a = self.args(&args[*np..]);
                format!("{}{{{}}}", n, a.join(", "))
            }
            EKind::Def(_) => {
                let n = e.print.clone().unwrap_or_else(|| e.name.clone());
                let a = self.args(&args);
                format!("{}({})", n, a.join(", "))
            }
            EKind::Local(n) => {
                let a = self.args(&args);
                Self::call(n, a)
            }
            EKind::IH(ih) => {
                let f = match &ih.field {
                    FieldRef::Name(n) => n.clone(),
                    FieldRef::Binder(_) => unreachable!(),
                };
                self.ih_call(ih, f, &args)
            }
            EKind::Split(_) => "?split_in_expression".into(),
        }
    }

    /// The body of a term whose bindings are already in scope.
    fn expr_body_of(&mut self, m: MVarId) -> String {
        self.expr(m)
    }

    fn motive(&mut self, m: MVarId) -> String {
        self.scope.push(vec![PName { display: "_".into(), kind: BK::Plain }]);
        let b = self.expr_body(m);
        self.scope.pop();
        b
    }

    fn stmt_body(&mut self, m: MVarId, indent: usize) -> String {
        let (d, i, args) = self.assign(m);
        let e = match self.head(d, i) {
            Ok(e) => e.clone(),
            Err(_) => return self.expr_body(m),
        };
        let pad = " ".repeat(indent);
        match &e.kind {
            EKind::Special(Special::Rw) => {
                let ev = self.expr(args[3]);
                let p = self.motive(args[4]);
                let body = self.stmt_body(args[5], indent);
                format!("%{} : {}\n{}{}", ev, p, pad, body)
            }
            EKind::Split(meta) => {
                let mut out = format!("match {}:", meta.vars.join(" "));
                for (ci, case) in meta.cases.iter().enumerate() {
                    let cm = args[ci];
                    // binders of the case
                    let mut block = Vec::new();
                    let mut pushed = 0;
                    let field_names: Vec<String> = case.binders.iter().map(|b| b.name.clone()).collect();
                    for bm in &case.binders {
                        match &bm.kind {
                            BinderKind::Field | BinderKind::Rebound => {
                                block.push(PName { display: bm.name.clone(), kind: BK::Plain });
                                self.used.push(bm.name.clone());
                                pushed += 1;
                            }
                            BinderKind::IH(ih) => {
                                let mut ih2 = ih.clone();
                                if let FieldRef::Binder(bi) = ih.field {
                                    ih2.field = FieldRef::Name(field_names[bi].clone());
                                }
                                block.push(PName { display: bm.name.clone(), kind: BK::IH(ih2) });
                            }
                        }
                    }
                    let has_block = !self.s.k.info[cm].names.is_empty();
                    if has_block {
                        self.scope.push(block);
                    }
                    let body = self.stmt_body(cm, indent + 4);
                    if has_block {
                        self.scope.pop();
                    }
                    for _ in 0..pushed {
                        self.used.pop();
                    }
                    let mut pats = Vec::new();
                    for pm in &case.pats {
                        let fs: Vec<String> = pm
                            .fields
                            .iter()
                            .map(|&bi| {
                                let n = &case.binders[bi].name;
                                if count_word(&body, n) >= 2 {
                                    format!("+{}", n)
                                } else {
                                    n.clone()
                                }
                            })
                            .collect();
                        pats.push(match pm.kind {
                            PatKind::Zero => "0n".to_string(),
                            PatKind::Succ => {
                                if fs[0].starts_with('+') {
                                    format!("1n+({})", fs[0])
                                } else {
                                    format!("1n+{}", fs[0])
                                }
                            }
                            PatKind::Other => format!("{}{{{}}}", pm.ctor, fs.join(", ")),
                        });
                    }
                    out.push_str(&format!("\n{}  case {}:\n{}    {}", pad, pats.join(" "), pad, body));
                }
                out
            }
            _ => self.expr_body(m),
        }
    }
}
