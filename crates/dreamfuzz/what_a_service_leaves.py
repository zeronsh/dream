import collections, concurrent.futures, itertools, os, subprocess, sys, tempfile

DREAM = os.path.abspath(os.environ.get("DREAM", "target/release/dream"))
OLD = os.environ.get("OLD")
KEEP = os.environ.get("DREAM_FUZZ_KEEP")
JOBS = int(os.environ.get("JOBS") or os.cpu_count())
CLEAN = {k: v for k, v in os.environ.items() if not k.startswith("DREAM_")} | {"NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1", "DREAM_CLOSES": "always"}

METHODS = {
    "get": ("    fn get() -> Option<str> from self", "    fn get(self) -> Option<str> { Some(self.a) }", "get"),
    "all": ("    fn all() -> Iter<(str, i64)>", "    fn all(self) -> Iter<(str, i64)> {\n        yield (self.a, 1)\n        yield (self.b, 2)\n    }", "pairs"),
    "words": ("    fn words() -> Iter<str>", "    fn words(self) -> Iter<str> { for w in self.a.split(' ') { yield w } }", "words"),
    "count": ("    fn count() -> Iter<i64>", "    fn count(self) -> Iter<i64> { for i in 0..self.a.len { yield i as i64 } }", "numbers"),
    "made": ("    fn made() -> Iter<String>\n        needs Alloc", "    fn made(self) -> Iter<String>\n        needs Alloc\n    {\n        yield self.a.to_string()\n        yield self.b.to_string()\n    }", "made"),
    "lists": ("    fn lists() -> Iter<Vec<str>>\n        needs Alloc", "    fn lists(self) -> Iter<Vec<str>>\n        needs Alloc\n    {\n        yield [self.a, self.b].to_vec()\n    }", "lists"),
    "size": ("    fn size() -> usize", "    fn size(self) -> usize { self.a.len }", "size"),
}
TEXTS = {
    "get": "    if S.get() is Some(t) { DO }",
    "pairs": "    for (t, n) in S.all() { DO }",
    "words": "    for t in S.words() { DO }",
    "numbers": None,
    "made": "    for t in S.made() { DO }",
    "lists": "    for l in S.lists() { for t in l { DO } }",
    "size": None,
}
RESULTS = {
    "String": ("String", "var r = String.new()", "r.push_str(t)", "r", "{r}", False),
    "strings": ("Vec<String>", "var r: Vec<String> = []", "r.push(t.to_string())", "r", "{r:?}", False),
    "numbers": ("Vec<usize>", "var r: Vec<usize> = []", "r.push(t.len)", "r", "{r:?}", False),
    "maybe": ("Option<String>", "var r: Option<String> = None", "r = Some(t.to_string())", "r", "{r:?}", False),
    "record": ("Told", "var r = Told {}", "r.name = t.to_string()\n        r.sizes.push(t.len)", "r", "{r.name} {r.sizes:?}", False),
    "pair": ("(String, usize)", "var r = (String.new(), 0usize)", "r = (t.to_string(), t.len)", "r", "{r.0} {r.1}", False),
    "nested": ("Vec<Vec<String>>", "var r: Vec<Vec<String>> = []", "r.push([t.to_string()])", "r", "{r:?}", False),
    "boxed": ("Box<Told>", "var r = Box.new(Told {})", "r.name = t.to_string()", "r", "{r.name}", False),
    "map": ("Map<String, usize>", "var r: Map<String, usize> = Map.new()", "r.insert(t.to_string(), t.len)", "r", "{r.len()}", False),
    "job": ("move fn() -> usize", "var r: Vec<String> = []", "r.push(t.to_string())", "move || r.len()", "{r()}", False),
    "str": ("str", "var r = \"\"", "r = t", "r", "{r}", True),
    "views": ("Vec<str>", "var r: Vec<str> = []", "r.push(t)", "r", "{r:?}", True),
    "maybe_view": ("Option<str>", "var r: Option<str> = None", "r = Some(t)", "r", "{r:?}", True),
    "named": ("Named", "var r = Named {}", "r.name = t", "r", "{r.name}", True),
    "both": ("(String, str)", "var r = (String.new(), \"\")", "r = (t.to_string(), t)", "r", "{r.0} {r.1}", True),
    "map_of_views": ("Map<str, usize>", "var r: Map<str, usize> = Map.new()", "r.insert(t, t.len)", "r", "{r.len()}", True),
    "view_job": ("move fn() -> usize", "var r = \"\"", "r = t", "move || r.len", "{r()}", True),
}
WAYS = ["function", "generic", "through", "failing", "method", "written"]
MEMORY = {
    "caller": "",
    "heap": "    provide Alloc = Heap {}\n",
}
HEAD = """use std.map.Map

struct Told { name: String = String.new(), sizes: Vec<usize> = [] }
struct Named { name: str = "" }
struct Here {}
enum Bad { Gone }
"""


def program(methods, used, result, way):
    ty, start, step, end, shown, _ = RESULTS[result]
    loop = TEXTS[METHODS[used][2]].replace("DO", "\n        " + step + "\n    ")
    if used == "made" and RESULTS[result][5]:
        return None
    end = end if end.startswith("move") else end
    body = f"    {start}\n{loop}\n    {end}\n"
    declared = "\n".join(METHODS[m][0] for m in methods)
    written = "\n".join(METHODS[m][1] for m in methods)
    s = HEAD + f"\nservice S {{\n{declared}\n}}\nstruct H {{ a: str, b: str }}\nimpl S for H {{\n{written}\n}}\n\n"
    needs = "needs Alloc, S"
    call = "asks()"
    if way == "function":
        s += f"fn asks() -> {ty}\n    {needs}\n{{\n{body}}}\n"
    elif way == "generic":
        s += f"fn asks<T>(seed: T) -> {ty}\n    {needs}\n{{\n{body}}}\n"
        call = "asks(7)"
    elif way == "through":
        s += f"fn inner() -> {ty}\n    {needs}\n{{\n{body}}}\nfn asks() -> {ty}\n    {needs}\n{{\n    inner()\n}}\n"
    elif way == "failing":
        s += f"fn may() -> {ty}\n    {needs}\n    fails Bad\n{{\n{body}}}\nfn asks() -> {ty}\n    {needs}\n{{\n    try may() else {{ panic(\"bad\") }}\n}}\n"
    elif way == "method":
        s += f"impl Here {{\n    fn asks(self) -> {ty}\n        {needs}\n    {{\n{body}    }}\n}}\n"
        call = "Here {}.asks()"
    else:
        s += f"fn asks(mut out: Option<{ty}>)\n    {needs}\n{{\n    out = Some(made())\n}}\nfn made() -> {ty}\n    {needs}\n{{\n{body}}}\n"
        call = None
    if call:
        s += f"fn told(n: usize) -> {ty}\n    needs Alloc\n{{\n    let (a, b) = (\"first {{n}} text of the handler\".to_string(), \"second {{n}}\".to_string())\n    provide S = H {{ a, b }}\n    {call}\n}}\n"
    else:
        s += f"fn told(n: usize) -> {ty}\n    needs Alloc\n{{\n    var out: Option<{ty}> = None\n    leave(mut out, n)\n    out else {{ panic(\"none\") }}\n}}\nfn leave(mut out: Option<{ty}>, n: usize)\n    needs Alloc\n{{\n    let (a, b) = (\"first {{n}} text of the handler\".to_string(), \"second {{n}}\".to_string())\n    provide S = H {{ a, b }}\n    asks(mut out)\n}}\n"
    s += f"fn main()\n    needs Alloc, Out\n{{\n    provide Alloc = Heap {{}}\n    for n in 0..3 {{\n        let r = told(n)\n        let over = [\"x\".repeat(24 + n), \"y\".repeat(9), \"z\".repeat(8)]\n        Out.println(\"{shown} {{over.len}}\")\n    }}\n}}\n"
    return s


def wanted(used, result):
    out = []
    for n in range(3):
        a, b = f"first {n} text of the handler", f"second {n}"
        kind = METHODS[used][2]
        t = {"get": [a], "pairs": [a, b], "words": a.split(" "), "made": [a, b], "lists": [a, b]}[kind]
        q = lambda x: '"' + x + '"'
        many = "[" + ", ".join(map(q, t)) + "]"
        shown = {
            "String": "".join(t), "strings": many, "numbers": str([len(x) for x in t]), "maybe": f"Some({q(t[-1])})",
            "record": f"{t[-1]} {[len(x) for x in t]}", "pair": f"{t[-1]} {len(t[-1])}", "nested": "[" + ", ".join(f"[{q(x)}]" for x in t) + "]",
            "boxed": t[-1], "map": str(len(set(t))), "job": str(len(t)), "str": t[-1], "views": many, "maybe_view": f"Some({q(t[-1])})",
            "named": t[-1], "both": f"{t[-1]} {t[-1]}", "map_of_views": str(len(set(t))), "view_job": str(len(t[-1])),
        }[result]
        out.append(shown + " 3")
    return "\n".join(out) + "\n"


def run(args, cwd):
    return subprocess.run(args, capture_output=True, text=True, env=CLEAN, cwd=cwd, errors="replace")


def one(job):
    methods, used, result, way = job
    source = program(methods, used, result, way)
    if source is None:
        return job, "NONE", ""
    with tempfile.TemporaryDirectory(prefix="leaves", dir=KEEP) as d:
        path = os.path.join(d, "p.dream")
        open(path, "w").write(source)
        said = run([DREAM, "check", "--no-cache", path], d)
        text = said.stdout + said.stderr
        others = [l for l in text.split("\n") if ": error" in l and not any(c in l for c in ("E0504", "E0505"))]
        if others:
            return job, "BROKEN", others[0] + "\n" + source
        refused = said.returncode != 0
        was = run([OLD, "check", "--no-cache", path], d).returncode != 0 if OLD else None
        note = {None: "", False: " main accepts", True: " main refuses"}[was]
        if RESULTS[result][5]:
            return (job, "REFUSED RIGHTLY" + note, "") if refused else (job, "WRONG", "a view of the handler leaves its block\n" + source)
        if refused:
            return job, "REFUSED WRONGLY" + note, text.split("\n")[0]
        for mode in (["--debug"], ["--release"], ["--interp"]):
            r = run([DREAM, "run", *mode, "--no-cache", path], d)
            if r.stdout != wanted(used, result) or r.returncode != 0:
                if "E0900" in r.stderr:
                    continue
                return job, "WRONG", f"{mode}: {r.stdout!r} {r.stderr[-300:]!r}, wanted {wanted(used, result)!r}\n{source}"
    return job, "RIGHT" + note, ""


def main():
    if KEEP:
        os.makedirs(KEEP, exist_ok=True)
    jobs = []
    asked = [m for m in METHODS if TEXTS[METHODS[m][2]]]
    for used in asked:
        for beside in [(), *((m,) for m in METHODS if m != used)]:
            for result in RESULTS:
                for way in WAYS if len(beside) == 0 or beside[0] in ("get", "all") else WAYS[:1]:
                    jobs.append(((used, *beside), used, result, way))
    part, parts = map(int, os.environ.get("PART", "0/1").split("/"))
    jobs = jobs[part::parts]
    counts = collections.Counter()
    wrongly = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for job, verdict, note in pool.map(one, jobs):
            counts[verdict] += 1
            if verdict in ("WRONG", "BROKEN"):
                print(verdict, job, note)
            if verdict.startswith("REFUSED WRONGLY"):
                wrongly[(job[0], job[2] if job[2] == "job" else "", job[3])] += 1
    for k, n in sorted(wrongly.items()):
        print("  refused, though nothing of the handler is in it:", *k, n)
    print(f"{len(jobs)} programs: {dict(counts)}")
    sys.exit(1 if counts["WRONG"] or counts["BROKEN"] or any(k[1] != "job" for k in wrongly) else 0)


main()
