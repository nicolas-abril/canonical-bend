//! canonical-engine: Canonical as a command.
//!
//! Reads one problem in Canonical's own input format (an `IRDecl` as JSON,
//! the format its Lean tactic exports with `+debug`), runs Canonical's prover
//! on it, and writes one JSON object per line to stdout:
//!
//!   {"term": <IRSpine>}                  a term of the problem's type
//!   {"done": REASON, "steps": N, ...}    the last line; REASON is one of
//!                                        "count", "exhausted", "timeout",
//!                                        "memory", "stopped" (SIGTERM)
//!   {"error": MESSAGE}                   Canonical refused the problem
//!
//! Nothing of the search lives here: the type theory, the constraint solving,
//! the heuristics and the parallel search are the canonical-core and
//! canonical-compat crates, from a fork that adds two things to upstream: a
//! declaration may carry a quantity (`usage`), and the search then counts
//! uses (canonical_core::linear); and the prover gives its terms as it finds
//! them, cheapest first (Prover::prove_each), where upstream's returns them
//! once it has the count asked for.

mod alloc;

use canonical_compat::ir::{IRDecl, IRExpr};
use canonical_core::prover::{Prover, Run};
use serde::Deserialize;
use std::collections::HashSet;
use std::io::{Read, Write};
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Arc;
use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: alloc::Counting = alloc::Counting;

const USAGE: &str = "usage: canonical-engine PROBLEM.json|- [--timeout SECONDS] [--count N] [--threads N] [--max-mem MB] [--ai]";

static FOUND: AtomicUsize = AtomicUsize::new(0);
static FINISHED: AtomicBool = AtomicBool::new(false);
static STOP: AtomicBool = AtomicBool::new(false);

// SIGTERM asks for the last line now: whoever reads has the term it wanted.
extern "C" fn on_term(_: libc::c_int) {
    STOP.store(true, Ordering::Relaxed);
}

fn say(line: &str) {
    let out = std::io::stdout();
    let mut out = out.lock();
    // The reader left: nothing more to do.
    if writeln!(out, "{}", line).is_err() || out.flush().is_err() {
        std::process::exit(0);
    }
}

fn fail(msg: &str) -> ! {
    say(&serde_json::json!({ "error": msg }).to_string());
    std::process::exit(2)
}

fn main() {
    let mut path: Option<String> = None;
    let mut timeout = 10.0f64;
    let mut count = 1usize;
    let mut threads = 4usize;
    let mut max_mem = 2048usize;
    let mut ai = false;
    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        let mut num = |what: &str| -> f64 {
            args.next().and_then(|v| v.parse::<f64>().ok()).unwrap_or_else(|| {
                eprintln!("canonical-engine: {} takes a number\n{}", what, USAGE);
                std::process::exit(64)
            })
        };
        match a.as_str() {
            "--timeout" => timeout = num("--timeout"),
            "--count" => count = num("--count") as usize,
            "--threads" => threads = num("--threads") as usize,
            "--max-mem" => max_mem = num("--max-mem") as usize,
            "--ai" => ai = true,
            _ if path.is_none() && (a == "-" || !a.starts_with("--")) => path = Some(a),
            _ => {
                eprintln!("canonical-engine: unknown argument {}\n{}", a, USAGE);
                std::process::exit(64)
            }
        }
    }
    let Some(path) = path else {
        eprintln!("{}", USAGE);
        std::process::exit(64)
    };

    alloc::cap((max_mem << 20) + (max_mem << 19) + (64 << 20));

    // The last resort, on a thread of its own: whatever the search is doing
    // (one step that never comes back, a write nobody reads, an exit that
    // waits on a lock), the process ends, with no cleanup, once its parent
    // is gone, well past its time, or two seconds after it was asked to
    // stop. Nothing below can keep it alive.
    {
        let parent = std::os::unix::process::parent_id();
        let born = Instant::now();
        let limit = timeout * 1.5 + 2.0;
        std::thread::Builder::new()
            .stack_size(64 << 10)
            .spawn(move || {
                let mut stopped: Option<Instant> = None;
                loop {
                    std::thread::sleep(Duration::from_millis(100));
                    if STOP.load(Ordering::Relaxed) && stopped.is_none() {
                        stopped = Some(Instant::now());
                    }
                    let orphan = std::os::unix::process::parent_id() != parent;
                    let late = born.elapsed().as_secs_f64() > limit;
                    let deaf = stopped.map_or(false, |t| t.elapsed() > Duration::from_secs(2));
                    if orphan || late || deaf {
                        const LAST: &[u8] = b"{\"done\":\"timeout\",\"steps\":0,\"found\":0}\n";
                        unsafe {
                            if !orphan {
                                libc::write(1, LAST.as_ptr() as *const libc::c_void, LAST.len());
                            }
                            libc::_exit(0);
                        }
                    }
                }
            })
            .expect("watchdog thread");
    }

    let mut text = String::new();
    let read = if path == "-" {
        std::io::stdin().read_to_string(&mut text).map(|_| ())
    } else {
        std::fs::File::open(&path).and_then(|mut f| f.read_to_string(&mut text)).map(|_| ())
    };
    if let Err(e) = read {
        fail(&format!("cannot read {}: {}", path, e));
    }
    // Canonical reports a malformed problem (an undeclared name, a symbol not
    // fully applied) by panicking; so does its stack guard.
    std::panic::set_hook(Box::new(|info| {
        let msg = if let Some(s) = info.payload().downcast_ref::<String>() {
            s.clone()
        } else if let Some(s) = info.payload().downcast_ref::<&'static str>() {
            s.to_string()
        } else {
            "internal panic".to_string()
        };
        fail(&msg)
    }));

    rayon::ThreadPoolBuilder::new()
        .num_threads(threads.max(1))
        .stack_size(256 << 20)
        .build_global()
        .expect("thread pool");

    unsafe {
        libc::signal(libc::SIGTERM, on_term as extern "C" fn(libc::c_int) as libc::sighandler_t);
    }

    let start = Instant::now();
    let run = Run::new(None);
    let worker_run: Arc<Run> = run.clone();
    let worker = std::thread::Builder::new()
        .stack_size(1 << 30)
        .spawn(move || {
            // A term nests as deep as its largest literal: no depth limit,
            // on this thread's stack. The problem is leaked with the rest.
            let mut de = serde_json::Deserializer::from_str(&text);
            de.disable_recursion_limit();
            let problem = match IRDecl::deserialize(&mut de).and_then(|p| de.end().map(|_| p)) {
                Ok(p) => p,
                Err(e) => fail(&format!("not a Canonical problem: {}", e)),
            };
            std::mem::forget(text);
            let (decl, tokens) = problem.to_problem();
            if ai {
                canonical_core::ai::start(&tokens);
            }
            let stop_run = worker_run.clone();
            let mut prover = Prover::new(decl.downgrade(), worker_run);
            let mut seen: HashSet<String> = HashSet::new();
            // Upstream's prover holds its terms until it has `count` of them.
            // Each is wanted as soon as it exists: they are taken as the
            // search completes them, and at the end of each round cheapest
            // first (Prover::prove_each); the same term may come again.
            let mut give = |prover: &mut Prover| {
                let expr = IRExpr::from(&*prover);
                let line = serde_json::json!({ "term": expr.spine }).to_string();
                if FOUND.load(Ordering::Relaxed) >= count || !stop_run.get() {
                    return ControlFlow::Break(());
                }
                if seen.insert(line.clone()) {
                    say(&line);
                    if FOUND.fetch_add(1, Ordering::Relaxed) + 1 >= count {
                        return ControlFlow::Break(());
                    }
                }
                ControlFlow::Continue(())
            };
            let solutions = prover.prove_each(usize::MAX, false, false, &mut give);
            // (the last round's terms: given already, unless the search ended without a round
            // after it, as when it was exhausted)
            if FOUND.load(Ordering::Relaxed) < count && stop_run.get() {
                let _ = prover.prove_held(solutions, &mut give);
            }
            let steps = prover.search_root.borrow().steps;
            FINISHED.store(true, Ordering::Release);
            // The problem is leaked on purpose: the process ends here.
            std::mem::forget(prover);
            std::mem::forget(decl);
            steps
        })
        .expect("worker thread");

    let parent = std::os::unix::process::parent_id();
    let mut reason = "";
    let mut asked: Option<Instant> = None;
    while !FINISHED.load(Ordering::Acquire) {
        std::thread::sleep(Duration::from_millis(5));
        if !reason.is_empty() {
            // The search reads `run` between steps; a step that does not come
            // back (a unification that never ends) would hold the process
            // past its bound.
            if asked.map_or(false, |t| t.elapsed() > Duration::from_secs(1)) {
                say(&serde_json::json!({
                    "done": reason,
                    "steps": 0,
                    "found": FOUND.load(Ordering::Relaxed),
                    "seconds": start.elapsed().as_secs_f64(),
                })
                .to_string());
                // no cleanup: an exit handler could wait on the stuck step
                unsafe { libc::_exit(0) }
            }
            if std::os::unix::process::parent_id() != parent {
                unsafe { libc::_exit(0) }
            }
            continue;
        }
        if STOP.load(Ordering::Relaxed) {
            reason = "stopped";
        } else if start.elapsed().as_secs_f64() > timeout {
            reason = "timeout";
        } else if alloc::allocated() > max_mem << 20 {
            reason = "memory";
        } else if std::os::unix::process::parent_id() != parent {
            // Orphaned: whoever asked is gone.
            std::process::exit(0);
        }
        if !reason.is_empty() {
            run.flag.store(false, Ordering::Relaxed);
            asked = Some(Instant::now());
        }
    }
    let steps = worker.join().unwrap_or(0);
    let found = FOUND.load(Ordering::Relaxed);
    if reason.is_empty() {
        reason = if found >= count { "count" } else { "exhausted" };
    }
    say(&serde_json::json!({
        "done": reason,
        "steps": steps,
        "found": found,
        "seconds": start.elapsed().as_secs_f64(),
    })
    .to_string());
    std::process::exit(0)
}
