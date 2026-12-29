import collections
import concurrent.futures
import itertools
import os
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or "/tmp/dream-run-by-helpers")
JOBS = int(os.environ.get("JOBS") or 6)
F = "move fn() needs Io"

HOLDS = {
    "itself": (F, "move f", "{ USE(j) }"),
    "a struct": ("Job", "Job { run: move f, name: text(k) }", "{ USE(j.run) }"),
    "a struct in a struct": ("Desk", "Desk { job: Job { run: move f, name: text(k) }, n: k }", "{ USE(j.job.run) }"),
    "an open struct": (f"Hold<{F}>", "Hold { x: move f, name: text(k) }", "{ USE(j.x) }"),
    "a list": (f"Vec<{F}>", "[move f]", "{ for r in j { USE(r) } }"),
    "a list, by its place": (f"Vec<{F}>", "[move f]", "{ USE(j[0]) }"),
    "a list of structs": ("Vec<Job>", "[Job { run: move f, name: text(k) }]", "{ for r in j { USE(r.run) } }"),
    "an option": (f"Option<{F}>", "Some(move f)", "{ if j is Some(r) { USE(r) } }"),
    "a pair": (f"({F}, usize)", "(move f, k)", "{ let (r, _) = j; USE(r) }"),
    "any": ("any Runs", "Job { run: move f, name: text(k) }", "{ WHOLE }"),
    "a list of lists": (f"Vec<Vec<{F}>>", "[[move f]]", "{ for l in j { for r in l { USE(r) } } }"),
    "another closure": (F, "{ let h: KIND = move || f(); move h }", "{ USE(j) }"),
}
USES = {
    "started": "s.START(X)",
    "in a closure": "s.START(|| (X)())",
    "by a helper": "begin(mut s, X)",
    "by an open helper": "begin_any(mut s, X)",
    "by two helpers": "begin_twice(mut s, X)",
    "by a callback": "with(X)",
    "by an open callback": "hand(X, |f| with(f))",
    "by a kept callback": "bus.tell(X)",
    "by a method of its owner": "bus.deliver(X)",
    "at once": "(X)()",
}
WHOLE = {
    "started": "s.START(|| j.go())",
    "by a helper": "begin_job(mut s, j)",
    "by two helpers": "begin_job_twice(mut s, j)",
    "at once": "j.go()",
}
WHERE = {
    "in a turn": "for i in 0..3usize { let k = first + i; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j: J = MADE; CALL; note() }",
    "in a block": "for i in 0..3usize { { let k = first + i; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j: J = MADE; CALL }; note() }",
    "made in the call": "for i in 0..3usize { let k = first + i; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j = MADE; CALL; note() }",
}
TASK = "Task<(), Cancelled>"
BEFORE = {
    "before it": "let k = first; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j: J = MADE; << CALL; note() >>",
    "before it, three times": "let k = first; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j: J = MADE; << for i in 0..3usize { CALL; note() } >>",
    "before it, in turns": "for i in 0..3usize { let k = first + i; let t = text(k); let f: KIND = move || { WAIT; let _ = seen.add(look(t)) }; let j: J = MADE; << CALL; note() >>; note() }",
}
HANDLES = {
    "given": ("Io.spawn(X)", f" -> {TASK}", "", ""),
    "given, in a closure": ("Io.spawn(|| (X)())", f" -> {TASK}", "", ""),
    "given, in a closure that moves": ("Io.spawn(move || (X)())", f" -> {TASK}", "", ""),
    "given by a helper": ("spawned(X)", f" -> {TASK}", "", ""),
    "given by an open helper": ("spawned_any(X)", f" -> {TASK}", "", ""),
    "put into a list": ("all.push(Io.spawn(X))", "", f"mut all: Vec<{TASK}> from j, ", "mut all, "),
    "put, in a closure": ("all.push(Io.spawn(|| (X)()))", "", f"mut all: Vec<{TASK}> from j, ", "mut all, "),
    "put by a helper": ("put(mut all, X)", "", f"mut all: Vec<{TASK}> from j, ", "mut all, "),
    "by a callback that spawns": ("with(X)", "", "", ""),
    "by a callback that spawns a closure": ("with(X)", "", "", ""),
    "by an open callback that spawns": ("hand(X, |f| with(f))", "", "", ""),
}
OF = {"tasks": ("Tasks<never>", "spawn", "Io.yield() else {}"), "threads": ("Threads<never>", "start", "rest()")}
HEAD = """use std.alloc.SharedHeap
use std.sync.Atomic
use std.task.{Cancelled, Task, TaskIo, Tasks}
use std.thread.{Threads, threads}
use std.time.millis

struct Job { run: move fn() needs Io, name: String }
struct Desk { job: Job, n: usize }
struct Hold<T> { x: T, name: String }
trait Runs { fn go(self) needs Io }
impl Runs for Job { fn go(self) needs Io { (self.run)() } }
struct Bus<O> { things: Vec<usize>, tell: move fn(O) }
impl<O> Bus<O> { fn deliver(self, o: O) { (self.tell)(o) } }
@noinline
fn text(n: usize) -> String needs Alloc { "text number {n} that needs a block" }
@noinline
fn look(s: str) -> usize { var n = 0usize; for b in s.bytes() { n = n *% 31 +% b as usize }; n }
@noinline
fn note() needs Alloc { var v: Vec<String> = []; for i in 0..6usize { v.push(text(900 + i)) } }
@noinline
fn rest() { var n = 0usize; for i in 0..3000usize { n = n *% 31 +% i }; if n == 7 { panic("no") } }
fn hand<T>(x: T, go: fn(T)) { go(x) }
"""
SPAWNED = """fn spawned(f: move fn() needs Io) -> Task<(), Cancelled> needs Io, Alloc { Io.spawn(f) }
fn spawned_any<F: move fn() needs Io>(f: F) -> Task<(), Cancelled> needs Io, Alloc { Io.spawn(|| f()) }
fn put(mut all: Vec<Task<(), Cancelled>> from f, f: move fn() needs Io) needs Io, Alloc { all.push(Io.spawn(f)) }
"""
BEGIN = {
    "tasks": """fn begin(mut s: SCOPE from f, f: move fn() needs Io) needs Io { s.START(f) }
fn begin_any<F: move fn() needs Io>(mut s: SCOPE from f, f: F) needs Io { s.START(|| f()) }
fn begin_twice(mut s: SCOPE from f, f: move fn() needs Io) needs Io { begin(mut s, f) }
fn begin_job(mut s: SCOPE from j, j: any Runs) needs Io { s.START(|| j.go()) }
fn begin_job_twice(mut s: SCOPE from j, j: any Runs) needs Io { begin_job(mut s, j) }
""",
    "threads": """@parallel
fn begin<F: move fn()>(mut s: SCOPE from f, f: F) { s.START(f) }
@parallel
fn begin_any<F: move fn()>(mut s: SCOPE from f, f: F) { s.START(|| f()) }
@parallel
fn begin_twice<F: move fn()>(mut s: SCOPE from f, f: F) { begin(mut s, f) }
""",
}


def cases():
    for holds, (_, made, _) in HOLDS.items():
        for use in WHOLE if holds == "any" else USES:
            for where, of, open_ in itertools.product([*WHERE, *BEFORE], OF, ("", "open", "bare")):
                if open_ == "bare" and (use not in ("by a callback", "by an open callback", "by a closure of it") or HOLDS[holds][0] == F and holds != "itself"):
                    continue
                if of == "threads" and (not open_ or holds == "any") or open_ and "Job" in HOLDS[holds][0]:
                    continue
                yield holds, use, where, of, open_
        if holds != "any":
            for use, where, open_ in itertools.product(HANDLES, [*WHERE, "at the end"], ("", "open")):
                if not (open_ and "Job" in HOLDS[holds][0]) and with_handles(holds, use, where, open_):
                    yield holds, use, where, "handles", open_


def with_handles(holds, use, where, open_):
    kind, made, body = HOLDS[holds]
    code, gives, more, given_more = HANDLES[use]
    at = body.index("USE(")
    end = body.index(")", at)
    single = "for " not in body and "if " not in body
    if gives and not single:
        return None
    body = body[:at] + code.replace("X", body[at + 4:end]) + body[end + 1:]
    given = kind.replace(F, "T") if open_ else kind
    helper = f"fn helper{'<T: BOUND>' if open_ else ''}({more}j: {given}{f', with: fn({given if holds == chr(0) else (chr(84) if open_ else F)})' if 'with(' in body else ''}){gives} needs Io, Alloc {body}\n"
    tail = {"by a callback that spawns": ", |f| all.push(Io.spawn(|| f()))", "by a callback that spawns a closure": ", |f| { let g = || f(); all.push(Io.spawn(g)) }", "by an open callback that spawns": ", |f| all.push(Io.spawn(|| f()))"}.get(use, "")
    call = f"helper({given_more}j{tail})"
    if gives:
        call = f"all.push({call})"
    end = "for x in move all { Io.wait(move x) else {} }"
    if where == "at the end":
        turns = BEFORE["before it, in turns"].replace("<< CALL; note() >>", f"var all: Vec<{TASK}> = []; CALL; CALL; note(); {end}")
    else:
        turns = f"var all: Vec<{TASK}> = []; {WHERE[where]}; {end}"
    turns = turns.replace("CALL", call).replace("WAIT", "Io.yield() else {}").replace("MADE", made).replace(": J =", f": {kind} =").replace("KIND", F)
    return helper, turns


def program(holds, use, where, of, open_):
    if of == "handles":
        helper, run = with_handles(holds, use, where, open_)
        return whole(HEAD + BEGIN["tasks"] + SPAWNED + helper, run, "tasks", "+%= 2 *%" if where == "at the end" else "+%=")
    kind, made, body = HOLDS[holds]
    scope, start, wait = OF[of]
    if holds == "any":
        body = body.replace("WHOLE", WHOLE[use])
    else:
        at = body.index("USE(")
        end = body.index(")", at) if "get()" not in body else body.index("()", at) + 2
        body = body[:at] + USES[use].replace("X", body[at + 4:end]) + body[end + 1:]
    text = "with(" in body or "bus." in body
    given = kind
    if open_:
        given = kind.replace(F, "T")
    more = ", with: fn(GIVEN)" if "with(" in body else ", bus: Bus<GIVEN>" if "bus." in body else ""
    tail = ", |f| s.START(|| f())" if "with(" in body else ", Bus { things: [1; 9], tell: move |f| f() }" if "bus." in body else ""
    takes_scope = "mut s" in body or "s.START" in body
    more = more.replace("GIVEN", "T" if open_ else F)
    helper = f"{'@parallel' if of == 'threads' else ''}\nfn helper{'<T: BOUND>' if open_ == 'open' else '<T>' if open_ else ''}({'mut s: SCOPE from j, ' if takes_scope else ''}j: {given}{more}){' needs Io' if of == 'tasks' else ''} {body}\n"
    call = f"helper({'mut s, ' if takes_scope else ''}j{tail})"
    turns = {**WHERE, **BEFORE}[where].replace("CALL", call).replace("WAIT", wait).replace("MADE", made).replace(": J =", f": {kind} =" if of == "tasks" and open_ != "bare" else " =")
    turns = turns if of == "threads" or open_ == "bare" else turns.replace("KIND", F)
    if of == "threads" or open_ == "bare":
        turns = turns.replace("let f: KIND =", "let f =").replace("let h: KIND =", "let h =")
    scope = "Io.scope" if of == "tasks" else "threads"
    if where in BEFORE:
        run = turns.replace("<<", f"{scope}(|mut s| {{").replace(">>", "})")
    else:
        run = f"{scope}(|mut s| {{ {turns} }})"
    return whole(HEAD + BEGIN[of] + helper, run, of, {"before it": "=", "before it, three times": "= 3 *%"}.get(where, "+%="))


def whole(head, run, of, each):
    scope, start, _ = OF[of]
    text = (head +
             f"fn all(seen: view Atomic<usize>, first: usize) needs shared Alloc, Io {{ {run} }}\n"
             "test \"it\" {\nlet seen = Atomic.new(0usize)\nfor first in 0..12usize {\nseen.store(0)\n"
             "{ provide Alloc = SharedHeap {}\nprovide Io = TaskIo.new()\nall(seen, first) }\n"
             "var want = 0usize\n{ provide Alloc = Heap {}\nfor i in 0..3usize { want EACH look(text(first + i * NEXT)) } }\nexpect seen.load() == want\n}\n}\n")
    return text.replace("EACH", each).replace("NEXT", "1" if each.startswith("+") else "0").replace("BOUND", F if of == "tasks" else "move fn()").replace("SCOPE", scope).replace("START", start)


def ran(args):
    env = {**os.environ, "NO_COLOR": "1", "DREAM_VERIFY": "1", "DREAM_CLOSES": "always"}
    try:
        done = subprocess.run([DREAM, *args], capture_output=True, text=True, timeout=60, env=env, errors="replace")
        return done.returncode, done.stdout + done.stderr
    except subprocess.TimeoutExpired:
        return 124, "too slow"


def look_at(case):
    file = KEEP / ("_".join(case).replace(" ", "-").replace(",", "") + ".dream")
    file.write_text(program(*case))
    for way in (["test"], ["test", "-O"]) + (() if case[3] == "threads" else (["test", "--interp"],)):
        code, said = ran([*way, "--no-cache", str(file)])
        if code != 0:
            return case, "refused" if "error E" in said else "crashed" if "no handler for Io in scope" in said else "WRONG", " ".join(way) + " " + said[:400]
    code, said = ran(["check", "--leaks", str(file)])
    return case, "named" if "W0526" in said else "right", said[:300]


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    every = list(cases())
    print(len(every), "cases in all", flush=True)
    if os.environ.get("PART"):
        part, parts = map(int, os.environ["PART"].split("/"))
        every = every[part::parts]
    counts, about = collections.Counter(), collections.defaultdict(collections.Counter)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for case, kind, why in pool.map(look_at, every):
            counts[kind] += 1
            about[kind].update(case)
            if kind == "WRONG" or os.environ.get("SHOW") == kind:
                print(kind, " | ".join(case), why, flush=True)
    print(dict(counts))
    for kind in counts:
        print(kind, about[kind].most_common(30))
    sys.exit(bool(counts["WRONG"]))


if __name__ == "__main__":
    main()
