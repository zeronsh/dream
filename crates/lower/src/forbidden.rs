use crate::cx::Cx;
use crate::{Lowered, is_users};
use dream_base::{Diag, FxHashMap, FxHashSet, SourceMap, Span};
use dream_ir::{BinOp, CastOp, Def, FuncId, Function, Inst, Sym, Term, Value};
use dream_obj::{Form, Os, extern_of};
use dream_thir::{CFn, DefId, ExprKind};

const STARTS_PROCESSES: [&str; 15] = ["fork", "vfork", "posix_spawn", "posix_spawnp", "execl", "execle", "execlp", "execv", "execve", "execvp", "execvP", "system", "popen", "forkpty", "daemon"];
const WRITES_CODE: [&str; 2] = ["pthread_jit_write_protect_np", "pthread_jit_write_with_callback_np"];
const PROTECTS_MEMORY: [&str; 2] = ["mmap", "mprotect"];
const PROTECTION: usize = 2;
const EXECUTABLE: i64 = 4;
const OF_TESTS: &str = "fork";
const NO_PROCESSES: &str = "an app on iOS cannot start another process";
const NO_CODE: &str = "an app on iOS gets no memory that can be executed";
const CHANGES_WHO_RUNS: [&str; 11] = ["setuid", "setgid", "seteuid", "setegid", "setreuid", "setregid", "setresgid", "setfsuid", "setfsgid", "setgroups", "initgroups"];
const SETS_THE_CLOCK: [&str; 4] = ["settimeofday", "clock_settime", "clock_adjtime", "adjtimex"];
const CHANGES_THE_SYSTEM: [&str; 13] = ["mount", "umount", "umount2", "chroot", "reboot", "swapon", "swapoff", "sethostname", "setdomainname", "init_module", "delete_module", "acct", "klogctl"];
const NO_OTHER_USER: &str = "Android ends an app that wants to run as another user";
const NO_CLOCK: &str = "Android ends an app that sets the clock of the system";
const NO_SYSTEM: &str = "Android ends an app that changes the system itself";
const OPENS_VULKAN: &str = "gpu.vulkan.Gpu.open";
const FOR_DIRECT3D: &str = "in this program the functions for the graphics card are made for Direct3D, and Vulkan cannot run them";
const ONE_OF_THEM: &str = "a program for Windows draws with one of the two: open `gpu.direct.Gpu`, or leave out `gpu.direct` and what uses it, like `ui`";

fn constant(f: &Function, v: Value) -> Option<i64> {
    let Def::Inst(i, _) = f.values[v].def else { return None };
    match f.insts[i].op {
        Inst::Iconst(_, n) => Some(n),
        Inst::Bin(BinOp::Or, a, b) => Some(constant(f, a)? | constant(f, b)?),
        Inst::Cast(CastOp::Zext | CastOp::Sext | CastOp::Trunc, _, a) => constant(f, a),
        _ => None,
    }
}

fn asks_for_code(f: &Function, callee: FuncId) -> Option<Span> {
    f.insts.iter_enumerated().find_map(|(i, node)| {
        let Inst::Call(dream_ir::Callee::Func(to), args) = node.op else { return None };
        let protection = *f.vals[args].get(PROTECTION)?;
        (to == callee && constant(f, protection)? & EXECUTABLE != 0).then_some(f.spans[i])
    })
}

fn place(f: &Function, of: FuncId) -> Option<Span> {
    let calls = |c: &dream_ir::Callee| matches!(c, dream_ir::Callee::Func(to) if *to == of);
    let inside = f.insts.iter_enumerated().find_map(|(i, node)| match &node.op {
        Inst::Call(c, _) if calls(c) => Some(f.spans[i]),
        Inst::FuncAddr(to) if *to == of => Some(f.spans[i]),
        _ => None,
    });
    let at_the_end = || {
        f.blocks.iter().find_map(|b| match &b.term {
            Term::Invoke { callee, .. } | Term::TailCall(callee, _) if calls(callee) => Some(b.term_span),
            _ => None,
        })
    };
    inside.or_else(at_the_end)
}

fn in_the_program(cx: &Cx, sources: &SourceMap, user: DefId, span: Span) -> Span {
    let own = cx.p.defs[user].span;
    if span.is_none() || sources.file_of(span.lo).is_some_and(|f| sources.file(f).module.starts_with("std.")) {
        return own;
    }
    let Some((declared, _)) = cx.p.fns.iter().find(|(d, s)| s.c == Some(CFn::Imported) && cx.p.defs[**d].span == span) else { return span };
    let calls = |d: DefId| cx.p.body(d)?.exprs.iter().find(|x| matches!(x.kind, ExprKind::Call { callee: dream_thir::Callee::Fn { def, .. }, .. } if def == *declared)).map(|x| x.span);
    std::iter::once(user).chain(cx.p.defs.ids().filter(|d| is_users(cx.p, sources, *d))).find_map(calls).unwrap_or(own)
}

fn is_android(cx: &Cx) -> bool {
    cx.opts.target.os == Os::Android && cx.opts.target.form == Form::Library
}
fn has_both_cards(cx: &Cx) -> bool {
    cx.opts.target.os == Os::Windows && cx.has_host("vulkan") && cx.has_host("direct")
}
pub fn reads_code(cx: &Cx) -> bool {
    cx.opts.target.os.is_ios() || is_android(cx) || has_both_cards(cx)
}

pub fn check(cx: &Cx, bodies: &Lowered, sources: &SourceMap) {
    if !reads_code(cx) {
        return;
    }
    let (os, is_android, is_direct) = (cx.opts.target.os, is_android(cx), has_both_cards(cx));
    let mut users: FxHashMap<FuncId, Vec<usize>> = FxHashMap::default();
    for (at, (_, c)) in bodies.iter().enumerate() {
        for s in &c.uses {
            if let Sym::Func(f) = s {
                users.entry(*f).or_default().push(at);
            }
        }
    }
    let is_users = |f: FuncId| {
        let def = cx.inst_of(f).key.def;
        def.is_some() && !matches!(cx.p.fns.get(&def).and_then(|s| s.c.as_ref()), Some(CFn::Imported)) && is_users(cx.p, sources, def)
    };
    let mut externs: Vec<(String, FuncId)> = users.keys().map(|f| (cx.name_of(&cx.inst_of(*f).key), *f)).collect();
    externs.sort();
    for (name, function) in externs {
        let symbol = match extern_of(&name) {
            _ if is_direct && name == OPENS_VULKAN => OPENS_VULKAN,
            Some((symbol, _)) if !is_direct => symbol,
            _ => continue,
        };
        let is_memory = os.is_ios() && PROTECTS_MEMORY.contains(&symbol);
        let what = match symbol {
            OPENS_VULKAN => FOR_DIRECT3D,
            s if is_android => match s {
                s if CHANGES_WHO_RUNS.contains(&s) => NO_OTHER_USER,
                s if SETS_THE_CLOCK.contains(&s) => NO_CLOCK,
                s if CHANGES_THE_SYSTEM.contains(&s) => NO_SYSTEM,
                _ => continue,
            },
            OF_TESTS if cx.opts.tests => continue,
            s if STARTS_PROCESSES.contains(&s) => NO_PROCESSES,
            s if WRITES_CODE.contains(&s) || is_memory => NO_CODE,
            _ => continue,
        };
        let mut seen: FxHashSet<usize> = FxHashSet::default();
        let mut work: Vec<(usize, Option<Span>, Option<FuncId>)> = vec![];
        for &at in &users[&function] {
            let (_, c) = &bodies[at];
            let span = if is_memory { asks_for_code(&c.f, function) } else { place(&c.f, function) };
            if !is_memory || span.is_some() {
                work.push((at, span, None));
            }
        }
        let mut next = 0;
        while next < work.len() {
            let (at, span, through) = work[next];
            next += 1;
            if !seen.insert(at) {
                continue;
            }
            let id = bodies[at].0;
            if is_users(id) {
                let span = in_the_program(cx, sources, cx.inst_of(id).key.def, span.unwrap_or(Span::NONE));
                let way = through.map(|f| cx.p.path(cx.inst_of(f).key.def)).filter(|w| !w.ends_with(symbol)).map_or(String::new(), |w| format!(" by way of `{w}`"));
                let d = Diag::error("E0907", span, what).note(format!("this reaches `{symbol}`{way}"));
                cx.diags.lock().unwrap().push(if is_direct { d.note(ONE_OF_THEM) } else { d });
                continue;
            }
            for &user in users.get(&id).into_iter().flatten() {
                let named = if cx.inst_of(id).key.def.is_some() { Some(id) } else { through };
                work.push((user, place(&bodies[user].1.f, id), named));
            }
        }
    }
}
