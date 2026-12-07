//! canonical-bend: fills `?TODO` holes in Bend 3 files with terms found by a
//! port of Canonical-min's search, and checks each with bend3.

#![allow(dead_code)]

mod alloc;
mod env;
mod kernel;
mod print;
mod problem;
mod search;
mod syntax;

#[global_allocator]
static GLOBAL: alloc::Counting = alloc::Counting;

use env::World;
use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use syntax::Expr;

const USAGE: &str = "usage: canonical-bend FILE.bend [options]

Fills the ?TODO holes of FILE.bend and of the files it imports (dependencies
first) with terms found by exhaustive search, each checked by bend3.

options:
  --hole NAME        only holes inside def NAME (or on line NAME); repeatable
  --timeout S        budget per hole (search and checks), in seconds (default 30)
  --depth N          iterative deepening rounds, 0 for no limit (default 0);
                     each round allows 5 more term nodes and 3x the entropy
  --count N          candidates to check with bend3 per hole (default 100)
  --premise NAME     add a def to the premises; repeatable
  --only-premises    premises are only Equal.sym/trans/cong, defs named in the
                     goal and context, and --premise ones (default: also every
                     def above the hole in its file and in its direct imports)
  --no-pairs         no simultaneous case splits on two variables
  --in-place         write the filled files over the originals
  --out PATH         write the filled main file to PATH
  --json             print the report as JSON
  --bend3 PATH       bend3 binary (default: $BEND3, else bend3 on PATH)
  --bend3-timeout S  limit per bend3 call (default 60)
  --max-mem MB       memory bound of the search (default 2048)
  --verbose          progress on stderr

exit status: 0 iff every asked hole was filled.";

struct Opts {
    file: PathBuf,
    holes: Vec<String>,
    timeout: f64,
    depth: usize,
    count: usize,
    premises: Vec<String>,
    only_premises: bool,
    pairs: bool,
    in_place: bool,
    out: Option<PathBuf>,
    json: bool,
    bend3: PathBuf,
    bend3_timeout: f64,
    max_mem: usize,
    verbose: bool,
}

fn parse_args() -> Result<Opts, String> {
    let mut a = std::env::args().skip(1);
    let mut o = Opts {
        file: PathBuf::new(),
        holes: vec![],
        timeout: 30.0,
        depth: 0,
        count: 100,
        premises: vec![],
        only_premises: false,
        pairs: true,
        in_place: false,
        out: None,
        json: false,
        bend3: std::env::var_os("BEND3").map(PathBuf::from).unwrap_or_else(|| PathBuf::from("bend3")),
        bend3_timeout: 60.0,
        max_mem: 2048,
        verbose: false,
    };
    let mut file = None;
    while let Some(x) = a.next() {
        let mut val = |name: &str| a.next().ok_or_else(|| format!("{} needs a value", name));
        match x.as_str() {
            "--hole" => o.holes.push(val("--hole")?),
            "--timeout" => o.timeout = val("--timeout")?.parse().map_err(|_| "bad --timeout")?,
            "--depth" => o.depth = val("--depth")?.parse().map_err(|_| "bad --depth")?,
            "--count" => o.count = val("--count")?.parse().map_err(|_| "bad --count")?,
            "--premise" => o.premises.push(val("--premise")?),
            "--only-premises" => o.only_premises = true,
            "--no-pairs" => o.pairs = false,
            "--in-place" => o.in_place = true,
            "--out" => o.out = Some(PathBuf::from(val("--out")?)),
            "--json" => o.json = true,
            "--bend3" => o.bend3 = PathBuf::from(val("--bend3")?),
            "--bend3-timeout" => o.bend3_timeout = val("--bend3-timeout")?.parse().map_err(|_| "bad --bend3-timeout")?,
            "--max-mem" => o.max_mem = val("--max-mem")?.parse().map_err(|_| "bad --max-mem")?,
            "--verbose" | "-v" => o.verbose = true,
            "-h" | "--help" => return Err(String::new()),
            _ if x.starts_with("--") => return Err(format!("unknown option {}", x)),
            _ => {
                if file.is_some() {
                    return Err("one file only".into());
                }
                file = Some(PathBuf::from(x))
            }
        }
    }
    o.file = file.ok_or("no file given")?;
    if o.in_place && o.out.is_some() {
        return Err("--in-place and --out exclude each other".into());
    }
    Ok(o)
}

fn find_in_path(name: &Path) -> Option<PathBuf> {
    if name.components().count() > 1 {
        return Some(name.to_path_buf());
    }
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let p = dir.join(name);
        if p.is_file() {
            return Some(p);
        }
    }
    None
}

// ---------------------------------------------------------------------------
// bend3

struct Bend3 {
    bin: PathBuf,
    timeout: f64,
    calls: usize,
    scratch: PathBuf,
}

enum Verdict {
    Ok,
    /// only TODOs left: their count
    Todos(usize),
    Fail(String),
}

impl Bend3 {
    fn run(&mut self, file: &Path) -> Result<String, String> {
        self.calls += 1;
        let out_path = self.scratch.join("bend3.out");
        let f = std::fs::File::create(&out_path).map_err(|e| e.to_string())?;
        let f2 = f.try_clone().map_err(|e| e.to_string())?;
        let dir = file.parent().unwrap_or(Path::new("."));
        let mut child = Command::new(&self.bin)
            .arg(file.file_name().unwrap())
            .arg("--verdict")
            .current_dir(dir)
            .stdin(Stdio::null())
            .stdout(Stdio::from(f))
            .stderr(Stdio::from(f2))
            .spawn()
            .map_err(|e| format!("cannot run {}: {}", self.bin.display(), e))?;
        let start = Instant::now();
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {
                    if start.elapsed().as_secs_f64() > self.timeout {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(format!("bend3 timed out after {}s", self.timeout));
                    }
                    std::thread::sleep(Duration::from_millis(3));
                }
                Err(e) => return Err(e.to_string()),
            }
        }
        std::fs::read_to_string(&out_path).map_err(|e| e.to_string())
    }

    fn verdict(&mut self, file: &Path) -> Verdict {
        let out = match self.run(file) {
            Ok(o) => o,
            Err(e) => return Verdict::Fail(e),
        };
        if out.contains("ALL PROOFS CHECK") {
            return Verdict::Ok;
        }
        for line in out.lines() {
            let l = line.trim();
            if let Some(rest) = l.strip_prefix("Error: ") {
                let mut it = rest.split_whitespace();
                if let (Some(n), Some(w), Some(f)) = (it.next(), it.next(), it.next()) {
                    if (w == "TODOs" || w == "TODO") && f.starts_with("found") {
                        if let Ok(n) = n.parse() {
                            return Verdict::Todos(n);
                        }
                    }
                }
            }
        }
        Verdict::Fail(short(&out))
    }
}

fn short(out: &str) -> String {
    let lines: Vec<&str> = out.lines().filter(|l| !l.trim().is_empty() && !l.contains("SOME PROOFS FAIL")).take(8).collect();
    lines.join("\n")
}

/// The goal and context bend3 prints for a named hole.
fn parse_probe(out: &str, hole: &str) -> Result<(String, Vec<(String, String)>), String> {
    let lines: Vec<&str> = out.lines().collect();
    let mut i = 0;
    let mut goal = None;
    while i < lines.len() {
        let l = lines[i].trim_start();
        if let Some(rest) = l.strip_prefix("- expected") {
            let mut g = rest.trim_start().strip_prefix(':').unwrap_or(rest).trim().to_string();
            i += 1;
            while i < lines.len() && !lines[i].trim_start().starts_with("- observed") {
                g.push(' ');
                g.push_str(lines[i].trim());
                i += 1;
            }
            if i < lines.len() {
                let obs = lines[i].trim_start()["- observed".len()..].trim_start().trim_start_matches(':').trim();
                if obs != format!("?{}", hole) {
                    return Err(format!("bend3 stops before the hole:\n{}", short(out)));
                }
            }
            goal = Some(g);
            break;
        }
        i += 1;
    }
    let goal = goal.ok_or_else(|| format!("bend3 did not print the hole's goal:\n{}", short(out)))?;
    let mut ctx = Vec::new();
    while i < lines.len() && lines[i].trim() != "Context:" {
        i += 1;
    }
    i += 1;
    while i < lines.len() {
        let l = lines[i].trim_start();
        let rest = match l.strip_prefix("- ") {
            Some(r) => r,
            None => break,
        };
        let name = rest.split_whitespace().next().unwrap_or("").to_string();
        let after = rest[name.len()..].trim_start();
        let ty = after.strip_prefix(':').ok_or("bad context line")?.trim().to_string();
        ctx.push((name, ty));
        i += 1;
    }
    Ok((goal, ctx))
}

// ---------------------------------------------------------------------------
// holes

#[derive(Clone)]
struct Report {
    file: String,
    line: usize,
    col: usize,
    def: String,
    status: &'static str,
    term: Option<String>,
    detail: String,
    candidates: usize,
    nodes: u64,
    secs: f64,
}

fn line_col(text: &str, off: usize) -> (usize, usize) {
    let before = &text[..off];
    let line = before.matches('\n').count() + 1;
    let col = off - before.rfind('\n').map(|p| p + 1).unwrap_or(0);
    (line, col)
}

fn find_path(e: &Expr, off: usize, path: &mut Vec<(Expr, Expr)>) -> bool {
    match e {
        Expr::Hole(_, o) => *o == off,
        Expr::Match(scruts, cases) => {
            for (pats, body) in cases {
                let n = path.len();
                for (s, p) in scruts.iter().zip(pats.iter()) {
                    path.push((s.clone(), p.clone()));
                }
                if find_path(body, off, path) {
                    return true;
                }
                path.truncate(n);
            }
            false
        }
        Expr::Let(_, a, b) | Expr::Rewrite(_, a, b) => find_path(a, off, path) || find_path(b, off, path),
        _ => {
            let mut found = false;
            e.walk(&mut |x| {
                if let Expr::Hole(_, o) = x {
                    if *o == off {
                        found = true;
                    }
                }
            });
            found
        }
    }
}

fn splice(text: &str, off: usize, len: usize, term: &str, col: usize) -> String {
    let pad = " ".repeat(col);
    let _ = pad;
    format!("{}{}{}", &text[..off], term, &text[off + len..])
}

struct Ctx<'a> {
    o: &'a Opts,
    base: PathBuf,
    b3: Bend3,
}

fn log(o: &Opts, msg: &str) {
    if o.verbose {
        eprintln!("[canonical-bend] {}", msg);
    }
}

fn process_file(cx: &mut Ctx, tmp_main: &Path, tmp_file: &Path, rel: &str, reports: &mut Vec<Report>) -> bool {
    let o = cx.o;
    let mut changed = false;
    let text0 = std::fs::read_to_string(tmp_file).unwrap_or_default();
    if syntax::todo_offsets(&text0).is_empty() {
        return false;
    }
    // Baseline, for information only: a file may fail before its holes are
    // filled (a spec that evaluates a def whose body is a hole); every
    // candidate is judged by bend3 on the whole file anyway.
    if let Verdict::Fail(msg) = cx.b3.verdict(tmp_file) {
        log(o, &format!("{} does not check before filling:\n{}", rel, msg));
    }
    let mut skip = 0usize;
    loop {
        let text = std::fs::read_to_string(tmp_file).unwrap_or_default();
        let offs = syntax::todo_offsets(&text);
        if skip >= offs.len() {
            break;
        }
        let off = offs[skip];
        let (line, col) = line_col(&text, off);
        let start = Instant::now();
        let mut rep = Report {
            file: rel.into(),
            line,
            col: col + 1,
            def: String::new(),
            status: "error",
            term: None,
            detail: String::new(),
            candidates: 0,
            nodes: 0,
            secs: 0.0,
        };
        let world = match World::load(tmp_main, &cx.base) {
            Ok(w) => w,
            Err(e) => {
                rep.detail = e;
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        let canon = std::fs::canonicalize(tmp_file).unwrap();
        let fidx = match world.files.iter().position(|f| f.path == canon) {
            Some(i) => i,
            None => {
                rep.detail = "file not loaded".into();
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        let module = &world.files[fidx].module;
        let def_index = module.defs.iter().position(|d| d.start <= off && off < d.end);
        let def_index = match def_index {
            Some(i) => i,
            None => {
                rep.status = "unsupported";
                rep.detail = "hole outside a def (or in a def canonical-bend cannot parse)".into();
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        let def = &module.defs[def_index];
        rep.def = def.name.clone();
        if !o.holes.is_empty() && !o.holes.iter().any(|h| *h == def.name || h.parse::<usize>().ok() == Some(line)) {
            skip += 1;
            continue;
        }
        log(o, &format!("{}:{}:{} in {}", rel, line, col + 1, def.name));
        // probe the goal
        let probe_text = format!("{}?cbgoal{}", &text[..off], &text[off + 5..]);
        std::fs::write(tmp_file, &probe_text).unwrap();
        let out = cx.b3.run(tmp_file);
        std::fs::write(tmp_file, &text).unwrap();
        let (goal_s, ctx_s) = match out.map_err(|e| e).and_then(|out| parse_probe(&out, "cbgoal")) {
            Ok(x) => x,
            Err(e) => {
                rep.detail = e;
                rep.secs = start.elapsed().as_secs_f64();
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        log(o, &format!("goal: {}", goal_s));
        let parsed = (|| -> Result<(Expr, Vec<(String, Expr)>), String> {
            let g = syntax::parse_expr_str(&goal_s).map_err(|e| format!("cannot parse goal {}: {}", goal_s, e))?;
            if let Some(r) = g.unsupported_reason() {
                return Err(format!("the goal is outside the fragment ({}): {}", r, goal_s));
            }
            let mut ctx = Vec::new();
            for (n, t) in &ctx_s {
                let e = syntax::parse_expr_str(t).unwrap_or_else(|e| Expr::Unsupported(e));
                ctx.push((n.clone(), e));
            }
            Ok((g, ctx))
        })();
        let (goal, ctx) = match parsed {
            Ok(x) => x,
            Err(e) => {
                rep.status = "unsupported";
                rep.detail = e;
                rep.secs = start.elapsed().as_secs_f64();
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        let line_text = text[..off].rsplit('\n').next().unwrap_or("");
        let after = text[off + 5..].split('\n').next().unwrap_or("");
        let stmt = line_text.trim().is_empty() && (after.trim().is_empty() || after.trim_start().starts_with('#'));
        let mut path = Vec::new();
        if let Ok(body) = &def.body {
            find_path(body, off, &mut path);
        }
        let hole = problem::HoleInfo { file: fidx, def, def_index, goal, ctx, stmt, path };
        let popts = problem::Opts {
            premises: o.premises.clone(),
            only_premises: o.only_premises,
            pairs: o.pairs,
            max_mem: alloc::allocated() + o.max_mem * 1024 * 1024,
        };
        let mut prob = match problem::build(&world, &hole, &popts) {
            Ok(p) => p,
            Err(e) => {
                rep.status = "unsupported";
                rep.detail = e;
                rep.secs = start.elapsed().as_secs_f64();
                reports.push(rep);
                skip += 1;
                continue;
            }
        };
        if std::env::var_os("CB_TRACE").is_some() {
            for (i, e) in prob.entries.iter().enumerate() {
                eprintln!("entry {} {} search={} rules={}", i, e.name, e.searchable, prob.search.k.rules[i].is_some());
            }
        }
        for n in &prob.notes {
            log(o, n);
        }
        log(
            o,
            &format!(
                "{} entries, {} searchable",
                prob.entries.len(),
                prob.entries.iter().filter(|e| e.searchable).count()
            ),
        );
        prob.search.deadline = start + Duration::from_secs_f64(o.timeout);
        let mut accepted: Option<String> = None;
        let mut last_refusal = String::new();
        let mut tried = 0usize;
        let mut seen: HashSet<String> = HashSet::new();
        let remaining = offs.len() - 1;
        let _ = remaining;
        if prob.search.init() {
            let entries = prob.entries.clone();
            let b3 = &mut cx.b3;
            let count = o.count;
            let verbose = o.verbose;
            prob.search.iddfs(if o.depth == 0 { usize::MAX } else { o.depth }, &mut |s| {
                let mut p = print::Printer::new(s, &entries);
                let term = p.root(stmt, col);
                if term.contains("?split_in_expression") || !seen.insert(term.clone()) {
                    return false;
                }
                tried += 1;
                if verbose {
                    eprintln!("[canonical-bend] candidate {}: {}", tried, term.replace('\n', "\n    "));
                }
                let filled = splice(&text, off, 5, &term, col);
                std::fs::write(tmp_file, &filled).unwrap();
                match b3.verdict(tmp_file) {
                    Verdict::Ok | Verdict::Todos(_) => {
                        accepted = Some(term);
                        return true;
                    }
                    Verdict::Fail(m) => {
                        last_refusal = m;
                        std::fs::write(tmp_file, &text).unwrap();
                    }
                }
                tried >= count
            });
        }
        rep.nodes = prob.search.nodes;
        rep.candidates = tried;
        rep.secs = start.elapsed().as_secs_f64();
        match accepted {
            Some(t) => {
                rep.status = "filled";
                rep.term = Some(t);
                changed = true;
                // the hole is gone; the next one is at the same skip index
            }
            None => {
                std::fs::write(tmp_file, &text).unwrap();
                let why = prob.search.aborted.clone().unwrap_or_else(|| "search space exhausted".into());
                if tried > 0 {
                    rep.status = "refused";
                    rep.detail = format!(
                        "bend3 refused all {} candidates ({}); last refusal:\n{}",
                        tried,
                        if tried >= o.count { "candidate limit".to_string() } else { why },
                        last_refusal
                    );
                } else {
                    rep.status = "not found";
                    rep.detail = format!("no term found ({})", why);
                }
                skip += 1;
            }
        }
        log(o, &format!("{} in {:.2}s", rep.status, rep.secs));
        reports.push(rep);
    }
    changed
}

fn json_str(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\t' => o.push_str("\\t"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn copy_tree(world: &World, main_idx: usize) -> Result<(PathBuf, PathBuf, Vec<(PathBuf, PathBuf, String)>), String> {
    // common ancestor of the user files
    let files: Vec<PathBuf> = world.dep_order(main_idx).iter().map(|&i| world.files[i].path.clone()).collect();
    let mut root = files[0].parent().unwrap().to_path_buf();
    for f in &files {
        while !f.starts_with(&root) {
            root = root.parent().ok_or("no common directory")?.to_path_buf();
        }
    }
    let tmp = std::env::temp_dir().join(format!("canonical-bend-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(|e| e.to_string())?;
    let mut map = Vec::new();
    for f in &files {
        let rel = f.strip_prefix(&root).unwrap().to_path_buf();
        let dst = tmp.join("tree").join(&rel);
        std::fs::create_dir_all(dst.parent().unwrap()).map_err(|e| e.to_string())?;
        std::fs::copy(f, &dst).map_err(|e| e.to_string())?;
        map.push((f.clone(), dst, rel.display().to_string()));
    }
    Ok((tmp, root, map))
}

fn main() {
    let o = match parse_args() {
        Ok(o) => o,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("error: {}", e);
            }
            eprintln!("{}", USAGE);
            std::process::exit(2);
        }
    };
    if std::env::var_os("CB_DEBUG_PARSE").is_some() {
        let t = std::fs::read_to_string(&o.file).unwrap();
        let m = syntax::parse_module(&t);
        for e in &m.errors { println!("ERR {}", e); }
        for d in &m.datas { println!("type {} ({} ctors)", d.name, d.ctors.len()); }
        for d in &m.defs { println!("def {} body={}", d.name, match &d.body { Ok(_) => "ok".to_string(), Err(e) => e.clone() }); }
        return;
    }
    let code = run(&o);
    std::process::exit(code);
}

fn run(o: &Opts) -> i32 {
    let bin = match find_in_path(&o.bend3) {
        Some(b) => b,
        None => {
            eprintln!("error: bend3 not found (set BEND3 or pass --bend3)");
            return 2;
        }
    };
    let bin = std::fs::canonicalize(&bin).unwrap_or(bin);
    let base = match std::env::var_os("BEND_BASE") {
        Some(b) => PathBuf::from(b),
        None => bin.parent().unwrap_or(Path::new(".")).join("base.bend"),
    };
    let world = match World::load(&o.file, &base) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: {}", e);
            return 2;
        }
    };
    let main_idx = world.files.len().min(2) - 1;
    let main_idx = if world.files.len() > 1 { 1 } else { main_idx };
    let (tmp, _root, map) = match copy_tree(&world, main_idx) {
        Ok(x) => x,
        Err(e) => {
            eprintln!("error: {}", e);
            return 2;
        }
    };
    let tmp_main = map.iter().find(|(src, _, _)| *src == world.files[main_idx].path).unwrap().1.clone();
    let mut cx = Ctx {
        o,
        base: base.clone(),
        b3: Bend3 { bin: bin.clone(), timeout: o.bend3_timeout, calls: 0, scratch: tmp.clone() },
    };
    let mut reports = Vec::new();
    let mut changed_files = Vec::new();
    for (src, dst, rel) in &map {
        if process_file(&mut cx, &tmp_main, dst, rel, &mut reports) {
            changed_files.push((src.clone(), dst.clone(), rel.clone()));
        }
    }
    let all_ok = reports.iter().all(|r| r.status == "filled");
    // write results
    let mut written = Vec::new();
    if o.in_place {
        for (src, dst, _) in &changed_files {
            if let Err(e) = std::fs::copy(dst, src) {
                eprintln!("error: cannot write {}: {}", src.display(), e);
            } else {
                written.push(src.display().to_string());
            }
        }
    } else if let Some(out) = &o.out {
        if let Err(e) = std::fs::copy(&tmp_main, out) {
            eprintln!("error: cannot write {}: {}", out.display(), e);
        } else {
            written.push(out.display().to_string());
        }
        for (src, _, _) in &changed_files {
            if *src != world.files[main_idx].path {
                eprintln!("warning: holes filled in dependency {} were not written (use --in-place)", src.display());
            }
        }
    }
    let _ = std::fs::remove_dir_all(&tmp);
    if o.json {
        let mut s = String::from("{\"holes\": [");
        for (i, r) in reports.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            s.push_str(&format!(
                "{{\"file\": {}, \"line\": {}, \"col\": {}, \"def\": {}, \"status\": {}, \"term\": {}, \"detail\": {}, \"candidates\": {}, \"nodes\": {}, \"seconds\": {:.3}}}",
                json_str(&r.file),
                r.line,
                r.col,
                json_str(&r.def),
                json_str(r.status),
                r.term.as_ref().map(|t| json_str(t)).unwrap_or("null".into()),
                json_str(&r.detail),
                r.candidates,
                r.nodes,
                r.secs
            ));
        }
        s.push_str(&format!(
            "], \"all_filled\": {}, \"bend3_calls\": {}, \"written\": [{}]}}",
            all_ok,
            cx.b3.calls,
            written.iter().map(|w| json_str(w)).collect::<Vec<_>>().join(", ")
        ));
        println!("{}", s);
    } else {
        if reports.is_empty() {
            println!("no holes to fill");
        }
        for r in &reports {
            println!(
                "{}:{}:{} {} {}: {} ({:.2}s, {} candidates, {} nodes)",
                r.file,
                r.line,
                r.col,
                if r.def.is_empty() { "-" } else { "in" },
                r.def,
                r.status.to_uppercase(),
                r.secs,
                r.candidates,
                r.nodes
            );
            if let Some(t) = &r.term {
                let pad = r.col - 1;
                for (i, l) in t.lines().enumerate() {
                    let l = if i == 0 { l } else { l.get(pad..).unwrap_or(l.trim_start()) };
                    println!("    {}", l.trim_end());
                }
            }
            if !r.detail.is_empty() {
                for l in r.detail.lines() {
                    println!("    | {}", l);
                }
            }
        }
        for w in &written {
            println!("wrote {}", w);
        }
    }
    if all_ok {
        0
    } else {
        1
    }
}
