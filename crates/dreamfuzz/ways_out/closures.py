import itertools, tempfile, os, pathlib, random, re, shutil, subprocess, sys, collections, concurrent.futures
HERE = pathlib.Path(__file__).parent
CC = [c.split("=") for c in os.environ.get("CC", "").split()]
MODES = os.environ.get("MODES", "--debug -O").split()
S = '"a text that lies on the heap {n(1)}"'
TYPES = {
    "text": ("String", f"let t: String = {S}"),
    "list": ("Vec<u64>", "let t: Vec<u64> = [1, 2, n(3) as u64]"),
    "texts": ("Vec<String>", f"let t: Vec<String> = [{S}, {S}]"),
    "struct": ("Whole", f"let t = Whole {{ name: {S}, more: [n(4)] }}"),
    "option": ("Option<String>", f"let t: Option<String> = Some({S})"),
    "pair": ("(usize, String)", f"let t: (usize, String) = (n(1), {S})"),
    "enum": ("Way", f"let t = Way.Named({S})"),
    "closure": ("move fn() -> usize", f"let u: String = {S}; let t: move fn() -> usize = move || u.len()"),
    "wide": ("Wide", f"let t = Wide {{ a: 1, b: 2, c: 3, d: 4, name: {S} }}"),
}
BODIES = {
    "eaten": "eaten_K(move t)",
    "eaten by any": "ate(move t)",
    "read": "seen_K(t)",
    "moved to a name": "{ let x = move t; seen_K(x) }",
    "moved and eaten": "{ let x = move t; eaten_K(move x) }",
    "handed back": "{ let x = same(move t); seen_K(x) }",
    "eaten if so": "if n(1) == 1 { eaten_K(move t) } else { 0 }",
    "eaten if not so": "if n(1) == 0 { eaten_K(move t) } else { 7 }",
    "a closure inside": "{ let g = move || eaten_K(move t); g() }",
    "a closure inside, no name": "same(move || eaten_K(move t))()",
    "eaten in a turn": "loop { break eaten_K(move t) }",
    "in a pair": "{ let p = (move t, 1usize); seen_K(p.0) + p.1 }",
    "disposed": "{ drop_K(move t); 3usize }",
    "nothing": "3usize",
    "reads a second": "eaten_K(move t) + q.len()",
    "gives a second": None,
    "gives a second and t": None,
    "shows a second": None,
    "copies a second": None,
    "changes a second": "{ let a = eaten_K(move t); q.push_str(\" and more text\"); q.len() + a }",
    "keeps a second": "{ let a = eaten_K(move t); keep.push(move q); a }",
    "keeps a copy": "{ let a = eaten_K(move t); keep.push(q.to_string()); a }",
    "a closure reads a second": "{ let a = eaten_K(move t); let g = || q.len(); g() + a }",
    "a second lent": "eaten_K(move t) + lent(|| q.len())",
    "a second by a view": "{ let v = q[..]; eaten_K(move t) + v.len() }",
    "a second if not": "if n(1) == 0 { eaten_K(move t) } else { q.len() }",
    "one of the two": "if n(1) == 0 { eaten_K(move t) } else { eaten_text(move q) }",
    "both": "eaten_K(move t) + eaten_text(move q)",
    "both and a third": "eaten_K(move t) + eaten_text(move q) + q3.b.len()",
    "a part of a third": "eaten_K(move t) + eaten_text(move q3.a)",
    "fills a second again": "{ let a = eaten_K(move t); q = \"new text {a}\".to_string(); q.len() }",
    "given": None,
    "given in a pair": None,
}
HANDED = {
    "called": "(F)()",
    "same": "same(F)()",
    "same twice": "same(same(F))()",
    "kept": "kept(F)()",
    "block": "({ F })()",
    "struct": "(Hold { f: F }.f)()",
    "struct by a function": "(hold(F).f)()",
    "tuple": "((F, 1usize).0)()",
    "tuple by a function": "(pair(F).0)()",
    "unwrapped": "some(F).unwrap()()",
    "match": "(match n(1) { _ => F })()",
    "broken out": "(loop { break F })()",
    "a method": "(F).me()()",
    "a method gives": "hold(F).take()()",
    "written type": "typed_K(F)()",
    "list": "listed_K(F).remove(0)()",
    "lent": "lent(F)",
    "once": "once(F)",
    "once through": "through(F)",
    "boxed": "boxed(F)",
    "any": "of_any(F)",
    "same, lent": "lent(same(F))",
    "same, once": "once(same(F))",
    "same, any": "of_any(same(F))",
    "is some": "(if some(F) is Some(move f) { f() } else { panic(\"none\") })",
    "once, not called": "maybe(F, n(1) == 0)",
    "once, may be called": "maybe(F, n(1) == 1)",
    "same, once, not called": "maybe(same(F), n(1) == 0)",
    "same, once, may be called": "maybe(same(F), n(1) == 1)",
    "sum": None,
    "named": "{ let f = F; f() }",
    "same, named": "{ let f = same(F); f() }",
    "struct, named": "{ let f = Hold { f: F }; (f.f)() }",
    "struct fn, named": "{ let f = hold(F); (f.f)() }",
    "never": "{ same(F); 5usize }",
    "never, let": "{ let f = same(F); 5usize }",
    "never, struct": "{ hold(F); 5usize }",
    "never, plain": "{ let f = F; 5usize }",
    "of two": "second(1usize, F)()",
    "chosen": "chosen(n(1) == 1, F, F0)()",
}
CAPS = ["move ||", "||"]
WHERE = {
    "here": "MAKE; r += USE",
    "inner heap": "MAKE; { provide Alloc = Heap {}; r += USE }",
    "inner arena": "MAKE; { provide Alloc = Arena {}; r += USE }",
    "turns": "for _ in 0..2usize { MAKE; r += USE }",
    "a parameter": "MAKE; r += WITH(move t)",
    "a closure": "MAKE; let whole = move || USE; r += whole()",
    "a branch": "MAKE; if n(1) == 1 { r += USE }",
    "a branch not taken": "MAKE; if n(1) == 0 { r += USE }",
    "used after": "MAKE; r += USE; r += AFTER",
    "as argument": "MAKE; r += plus(USE, n(2))",
    "in text": "MAKE; let shown: String = \"{USE}\"; r += shown.len()",
}
HEAD = """use std.alloc.{Arena, Heap}
use guard.guard
struct Whole { name: String, more: Vec<usize> }
struct Wide { a: usize, b: usize, c: usize, d: usize, name: String }
struct Two { a: String, b: String }
enum Way { Named(String), Gone }
struct Hold<F> { f: F }
impl<F> Hold<F> { fn take(move self) -> F { move self.f } }
trait Me { fn me(move self) -> Self { self } }
impl<F> Me for F {}
trait Sized2 { fn size(self) -> usize }
@noinline
fn n(x: usize) -> usize { x }
fn plus(a: usize, b: usize) -> usize { a + b }
fn same<F>(move f: F) -> F { f }
@noinline
fn kept<F>(move f: F) -> F { f }
fn hold<F>(move f: F) -> Hold<F> { Hold { f: move f } }
fn pair<F>(move f: F) -> (F, usize) { (move f, 1) }
fn some<F>(move f: F) -> Option<F> { Some(move f) }
fn second<A, F>(a: A, move f: F) -> F { f }
fn chosen<F, G>(b: bool, move f: F, move g: G) -> F { f }
fn lent<R>(f: fn() -> R) -> R { f() }
fn once<R>(f: once fn() -> R) -> R { f() }
fn maybe(f: once fn() -> usize, c: bool) -> usize { if c { f() } else { 7 } }
fn through<R>(f: once fn() -> R) -> R { once(|| f()) }
fn boxed<R>(move f: move fn() -> R) -> R { f() }
fn of_any<R, F: move fn() -> R>(move f: F) -> R { f() }
"""
SEEN = {"text": "t.len()", "list": "t.len()", "texts": "t[1].len()", "struct": "t.name.len() + t.more.len()", "option": "if t is Some(x) { x.len() } else { 0 }",
        "pair": "t.1.len()", "enum": "match t { Named(x) => x.len(), Gone => 0 }", "closure": "t()", "wide": "t.name.len() + t.d"}
for k, (ty, _) in TYPES.items():
    HEAD += f"""fn seen_{k}(t: {ty}) -> usize {{ {SEEN[k]} }}
fn eaten_{k}(move t: {ty}) -> usize {{ {SEEN[k]} }}
fn drop_{k}(move t: {ty}) {{}}
fn typed_{k}(move f: move fn() -> R) -> move fn() -> R {{ f }}
fn listed_{k}(move f: move fn() -> R) -> Vec<move fn() -> R> needs Alloc {{ var l: Vec<move fn() -> R> = []; l.push(move f); l }}
""".replace("R", "usize")
    HEAD += f"""fn typed_{k}_g(move f: move fn() -> R) -> move fn() -> R {{ f }}
fn listed_{k}_g(move f: move fn() -> R) -> Vec<move fn() -> R> needs Alloc {{ var l: Vec<move fn() -> R> = []; l.push(move f); l }}
""".replace("R", ty)
    HEAD += f"""fn typed_{k}_p(move f: move fn() -> R) -> move fn() -> R {{ f }}
fn listed_{k}_p(move f: move fn() -> R) -> Vec<move fn() -> R> needs Alloc {{ var l: Vec<move fn() -> R> = []; l.push(move f); l }}
""".replace("R", f"({ty}, usize)")
HEAD += "fn ate<T>(move t: T) -> usize { let x = move t; 3 }\n"
def cases():
    for c in itertools.product(TYPES, BODIES, CAPS, HANDED, WHERE):
        yield c
def text(i, case):
    ty, body, cap, handed, where = case
    T, make = TYPES[ty]
    b, sfx, wrap = BODIES[body], "", "{}"
    if body == "given": b, sfx, wrap = "move t", "_g", "eaten_K({})"
    if body == "given in a pair": b, sfx, wrap = "(move t, 1usize)", "_p", "{{ let p = {}; seen_K(p.0) }}"
    if body == "gives a second": b, sfx, wrap = "{ let a = eaten_K(move t); move q }", "_x", "eaten_text({})"
    if body == "gives a second and t": b, sfx, wrap = "(move t, move q)", "_x", "{{ let p = {}; seen_K(p.0) + p.1.len() }}"
    if body == "shows a second": b, sfx, wrap = "{ let a = eaten_K(move t); q[..] }", "_x", "{}.len()"
    if body == "copies a second": b, sfx, wrap = "(eaten_K(move t), q.to_string())", "_x", "{{ let p = {}; p.0 + p.1.len() }}"
    second = ' '.join([b]).find("q") >= 0
    make2 = f'; var q: String = "a second text of its own {{n(2)}}"; let q3 = Two {{ a: {S}, b: {S} }}; var keep: Vec<String> = []' if second else ""
    h = HANDED[handed]
    if h is None: h = "({ let k = n(1); move F })()" if False else "(same(F)() )"
    if "5usize" in h or handed in (): wrap = "{}"
    h = h.replace("_K", f"_{ty}{sfx}")
    use = wrap.format(h).replace("F0", "|| 1usize").replace("(F", "(" + cap + " " + b)
    use = re.sub(r"\bF\b", lambda _: cap + " " + b, use)
    use = use.replace("_K", "_" + ty)
    w = WHERE[where]
    out = ""
    if "WITH" in w:
        out = f"fn with{i}(move t: {T}) -> usize needs Alloc {{ {make2[2:]}{';' if second else ''} {use} }}\n"
        w = w.replace("WITH", f"with{i}")
    if "AFTER" in w: w = w.replace("AFTER", "q.len() + keep.len()" if second else "0")
    if "WITH" not in WHERE[where]: make += make2
    w = w.replace("MAKE", make).replace("USE", use)
    return out + f"fn c{i}() needs Out, Alloc {{ var b = [0usize; 3]; var r = 0usize; {{ provide Alloc = guard(mut b); {w} }}; Out.println(\"{i} {{r}} {{b:?}}\") }}\n"
def one(chunk, name, path):
    d = pathlib.Path(os.environ.get("KEEP", os.path.join(tempfile.gettempdir(), "ways_out"))) / f"{chunk[0][0]}_{name}"
    shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    shutil.copy(HERE / "guard.dream", d); shutil.copy(HERE / "dream.assume", d)
    env = dict(os.environ, DREAM_DIAGNOSTICS="short", NO_COLOR="1")
    res = {}
    live = dict(chunk)
    texts = {i: text(i, c) for i, c in live.items()}
    def write(ids):
        lines, src = {}, HEAD
        for i in ids:
            at = src.count("\n") + 1
            for k in range(texts[i].count("\n")): lines[at + k] = i
            src += texts[i]
        src += "fn main() needs Out, Alloc { " + "; ".join(f"c{i}()" for i in ids) + " }\n"
        (d / "main.dream").write_text(src)
        return lines
    def dream(*a):
        try: p = subprocess.run([path, *a, "--accept-assume", "main.dream"], cwd=d, env=env, capture_output=True, text=True, timeout=100, errors="replace")
        except subprocess.TimeoutExpired: return "TIMEOUT", "TIMEOUT", 1
        return p.stdout, p.stderr, p.returncode
    ids = list(live)
    for _ in range(60):
        lines = write(ids)
        o, e, rc = dream("check", "--no-cache")
        if rc == 0: break
        bad = {}
        for m in re.finditer(r"main\.dream:(\d+):\d+:? (?:error )?(?:error\[?)?.*?(E\d{4})[^\n]*", e + o):
            i = lines.get(int(m[1]))
            if i is not None: bad.setdefault(i, m[0].split(" ", 1)[1][:150])
        if not bad: return {i: {"ODD": (e + o)[:600]} for i in live}
        for i, why in bad.items(): res[i] = {"refused": why}
        ids = [i for i in ids if i not in bad]
        if not ids: return res
    for i in ids: res[i] = {}
    for mode in MODES:
        left = list(ids)
        while left:
            write(left)
            o, e, rc = dream("run", mode, "--no-cache")
            done = set()
            for l in o.splitlines():
                m = re.match(r"(\d+) (.*)", l)
                if m and int(m[1]) in texts: res[int(m[1])][mode] = m[2].replace("18446744073709551615", "-1"); done.add(int(m[1]))
            rest = [i for i in left if i not in done]
            if rest:
                res[rest[0]][mode] = "CRASH " + re.sub(r"\s+", " ", e)[:130]
                rest = rest[1:]
            left = rest
    shutil.rmtree(d)
    return res
chosen = None
def main():
    allc = list(chosen.items()) if chosen else list(enumerate(cases()))
    if os.environ.get("ONLY"): allc = [x for x in allc if re.search(os.environ["ONLY"], " | ".join(x[1]))]
    share = float(os.environ.get("SHARE", "1"))
    r = random.Random(int(os.environ.get("SEED", "1")))
    if os.environ.get("PART"):
        a, b = map(int, os.environ["PART"].split("/")); r.shuffle(allc); allc = allc[a::b]
    if share < 1: allc = r.sample(allc, int(len(allc) * share))
    r.shuffle(allc)
    size = int(os.environ.get("SIZE", "80"))
    chunks = [allc[i:i + size] for i in range(0, len(allc), size)]
    names = dict(allc); total = {n: {} for n, _ in CC}
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", "6"))) as ex:
        jobs = {ex.submit(one, c, n, p): n for c in chunks for n, p in CC}
        for j in concurrent.futures.as_completed(jobs): total[jobs[j]].update(j.result())
    counts = collections.Counter(); shown = collections.defaultdict(list)
    for i, c in names.items():
        verdict = {}
        for n, _ in CC:
            v = total[n][i]
            if "ODD" in v: k = "odd"
            elif "refused" in v: k = "refused " + re.search(r"E\d+", v["refused"])[0]
            else:
                vals = list(v.values())
                worst = "fine"
                for x in vals:
                    if x.startswith("CRASH"): worst = "BROKEN"; break
                    b = eval(x.split(" ", 1)[1])
                    if b[1] or b[2]: worst = "BROKEN"; break
                    if b[0]: worst = "leaks"
                k = worst
            verdict[n] = k; counts[n, k] += 1
        vals = {json for n, _ in CC for json in [str(sorted(total[n][i].items()))] if "refused" not in total[n][i]}
        nums = {x.split(" ")[0] for n, _ in CC for m, x in total[n][i].items() if m in MODES and not x.startswith("CRASH")}
        key = " / ".join(verdict[n] for n, _ in CC) + (" NUMBERS" if len(nums) > 1 else "")
        shown[key].append((i, c))
    import pickle; pickle.dump((names, total), open(os.environ.get("OUT", os.path.join(tempfile.gettempdir(), "ways_out.pickle")), "wb"))
    for k, v in sorted(shown.items(), key=lambda x: -len(x[1])):
        print(f"{len(v):6} {k}")
        for i, c in v[:int(os.environ.get('SHOW', '3'))]: print("        ", i, " | ".join(c), "" if "refused" not in k and "odd" not in k else {n: str(list(total[n][i].values())[0])[:200] for n, _ in CC})
if __name__ == "__main__": main()
