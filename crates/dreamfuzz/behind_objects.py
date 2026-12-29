import collections
import concurrent.futures
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-behind-objects-"))
JOBS = int(os.environ.get("JOBS") or 4)

VIEWS = {
    "list": ("Vec<u32>", "[1, 2]", False),
    "text": ("String", '"abc".to_string()', False),
    "number": ("u32", "7", False),
    "lock": ("Lock<String>", 'Lock.new("abc".to_string())', True),
    "cell": ("Ref<u64>", "Ref.new(7u64)", True),
    "channel": ("Channel<String>", "Channel<String>.new(2)", True),
    "list of locks": ("Vec<Lock<String>>", '{ var v: Vec<Lock<String>> = []; v.push(Lock.new("abc".to_string())); v }', True),
    "struct with a lock": ("Held", 'Held { n: 1, inner: Lock.new("abc".to_string()) }', True),
    "object": ("any Shares", 'Held { n: 1, inner: Lock.new("abc".to_string()) }', None),
}
KINDS = {
    "own": ("C.View", "part.make()", "", "", ""),
    "of its type": ("C.View.Inner", "part.make().inner()", "", "", ""),
    "of a trait above": ("C.Other", "part.other()", "", "", ""),
    "of a trait with a type": ("<C as Conv<u8>>.Out", "part.conv(1u8)", " + Conv<u8>", "", ""),
    "promised by the function": ("C.Free", "part.free()", "", "", ", C.Free: Owned"),
}
HOLDERS = {
    "itself": ("{t}", "{e}", ""),
    "list": ("Vec<{t}>", "{{ var v: Vec<{t}> = []; v.push({e}); v }}", ""),
    "box": ("Box<{t}>", "Box.new({e})", ""),
    "map": ("Map<u32, {t}>", "{{ var v: Map<u32, {t}> = Map.new(); v.insert(1, {e}); v }}", ""),
    "option": ("Option<{t}>", "Some({e})", ""),
    "tuple": ("(u32, {t})", "(1, {e})", ""),
    "array": ("[{t}; 1]", "[{e}]", ""),
    "list of tuples": ("Vec<(u32, {t})>", "{{ var v: Vec<(u32, {t})> = []; v.push((1, {e})); v }}", ""),
    "enum": ("Maybe<C>", "Maybe.Some({e})", "enum Maybe<C: BOUND> {{ Nothing, Some({t}) }}"),
    "struct": ("Inner<C>", "Inner {{ n: 1, x: {e} }}", "struct Inner<C: BOUND> {{ n: u32, x: {t} }}"),
    "list in a struct": ("Inner<C>", "{{ var v: Vec<{t}> = []; v.push({e}); Inner {{ n: 1, x: move v }} }}", "struct Inner<C: BOUND> {{ n: u32, x: Vec<{t}> }}"),
}
MAKE = "Hosted<C> { value: VALUE, part: One {} }"
WAYS = {
    "result": ("fn hide<C: BOUND>(part: C) -> any ProgramWHERE needs Alloc { let hosted: Hosted<C> = Hosted { value: VALUE }\n hosted }", "let all: Vec<any Program> = [hide(One {})]\n Out.println(\"{all[0].number()}\")"),
    "list of the caller": ("fn hide<C: BOUND>(mut all: Vec<any Program>, part: C)WHERE needs Alloc { let hosted: Hosted<C> = Hosted { value: VALUE }\n all.push(hosted) }", "var all: Vec<any Program> = []\n hide(mut all, One {})\n Out.println(\"{all[0].number()}\")"),
    "local": ("fn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }", "hide(One {})"),
    "through a function": ("fn deep<D: BOUND>(part: D)WHERD needs Alloc, Out { hide(part) }\nfn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }", "deep(One {})"),
    "function that calls itself": ("fn hide<C: BOUND>(part: C, n: usize)WHERE needs Alloc, Out { if n > 0 { return hide(part, n - 1) }\n let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }", "hide(One {}, 2)"),
    "closure": ("fn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let make = || { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n all[0].number() }\n Out.println(\"{make()}\") }", "hide(One {})"),
    "named function": ("fn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }", "let f = hide<One>\n f(One {})"),
    "method": ("struct Way<C> { part: C }\nimpl<C: BOUND> Way<C>WHERE { fn hide(self) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }", "Way { part: One {} }.hide()"),
    "method of a trait": ("trait Runs { fn hide(self) needs Alloc, Out }\nstruct Way<C> { part: C }\nimpl<C: BOUND> Runs for Way<C>WHERE { fn hide(self) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }", "Way { part: One {} }.hide()"),
    "bound": ("trait Runs { fn hide(self) needs Alloc, Out }\nstruct Way<C> { part: C }\nimpl<C: BOUND> Runs for Way<C>WHERE { fn hide(self) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nfn run<R: Runs>(r: R) needs Alloc, Out { r.hide() }", "run(Way { part: One {} })"),
    "object of another trait": ("trait Runs { fn hide(self) needs Alloc, Out }\nstruct Way<C> { part: C }\nimpl<C: BOUND> Runs for Way<C>WHERE { fn hide(self) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }", "let r: any Runs = Way { part: One {} }\n r.hide()"),
    "type of the method": ("trait Takes { fn hide<C: BOUND>(self, part: C)WHERE needs Alloc, Out }\nstruct Way {}\nimpl Takes for Way { fn hide<C: BOUND>(self, part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nfn run<R: Takes>(r: R) needs Alloc, Out { r.hide(One {}) }", "run(Way {})"),
    "method with a type of its own": ("struct Way<X> { x: X }\nimpl<X: BOUND> Way<X> { fn hide<C: BOUND>(self, part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }", "Way { x: One {} }.hide(One {})"),
    "method with a type of its own, bound": ("trait Takes { fn hide<C: BOUND>(self, part: C)WHERE needs Alloc, Out }\nstruct Way<X> { x: X }\nimpl<X: BOUND> Takes for Way<X> { fn hide<C: BOUND>(self, part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nfn run<R: Takes>(r: R) needs Alloc, Out { r.hide(One {}) }", "run(Way { x: One {} })"),
    "method with a type of its own, type of the impl": ("trait Takes { fn hide<X: BOUND>(self, x: X) needs Alloc, Out }\nstruct Way<C> { part: C }\nimpl<C: BOUND> Takes for Way<C>WHERE { fn hide<X: BOUND>(self, x: X) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: OWNVALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nfn run<R: Takes>(r: R) needs Alloc, Out { r.hide(One {}) }", "run(Way { part: One {} })"),
    "default method": ("trait Way<C: BOUND>WHERE { fn part(self) -> C\n fn hide(self) needs Alloc, Out { let part = self.part()\n let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nstruct It {}\nimpl Way<One> for It { fn part(self) -> One { One {} } }", "It {}.hide()"),
    "default method, bound": ("trait Way<C: BOUND>WHERE { fn part(self) -> C\n fn hide(self) needs Alloc, Out { let part = self.part()\n let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nstruct It {}\nimpl Way<One> for It { fn part(self) -> One { One {} } }\nfn run<R: Way<One>>(r: R) needs Alloc, Out { r.hide() }", "run(It {})"),
    "default method, object": ("trait Way<C: BOUND>WHERE { fn part(self) -> C\n fn hide(self) needs Alloc, Out { let part = self.part()\n let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }\nstruct It {}\nimpl Way<One> for It { fn part(self) -> One { One {} } }", "let r: any Way<One> = It {}\n r.hide()"),
    "service": ("service Hide { fn hide() needs Alloc, Out }\nstruct Way<C> { part: C }\nimpl<C: BOUND> Hide for Way<C>WHERE { fn hide(self) needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") } }", "provide Hide = Way { part: One {} }\n Hide.hide()"),
    "given as a function": ("fn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }\nfn call<T>(f: fn(T), t: T) { f(t) }", "call(hide, One {})"),
    "task": ("fn hide<C: BOUND>(part: C)WHERE needs Alloc, Out { let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n Out.println(\"{all[0].number()}\") }", "let done = Io.wait(Io.spawn(|| { hide(One {})\n 1 }))"),
    "text of a value": ("struct Way<C> { part: C }\nimpl<C: BOUND> Display for Way<C>WHERE { fn fmt(self, mut out: Fmt) { provide Alloc = Heap {}\n let hosted: Hosted<C> = Hosted { value: VALUE }\n let all: Vec<any Program> = [hosted]\n out.write(\"{all[0].number()}\") } }", "Out.println(\"{Way { part: One {} }}\")"),
}
ONLY_RIGHT_MAY_BE_REFUSED = {"text of a value", "service"}


def program(view, kind, holder, way):
    ty, made, _ = VIEWS[view]
    shown, value, more, _, promise = KINDS[kind]
    bound = "Part" + more
    holds, builds, needs = HOLDERS[holder]
    if shown.startswith("<"):
        shown = "C.Out"
        bound = "Part + Conv<u8>"
    held, build = holds.format(t=shown), builds.format(t=shown, e=value)
    where = f" where {promise[2:]}" if promise else ""
    declared = needs.format(t=shown).replace("BOUND", bound)
    if promise and declared:
        declared = re.sub(r"(struct|enum) (\w+)<C: (.*?)> \{", rf"\1 \2<C: \3>{where} {{", declared)
    fns, calls = WAYS[way]
    if "self) needs" in fns or "fn fmt(self" in fns:
        build = build.replace("part.", "self.part.")
    fns = fns.replace("BOUND", bound).replace("WHERE", where).replace("WHERD", where.replace("C.", "D.")).replace("OWNVALUE", build.replace("part.", "self.part.")).replace("VALUE", build)
    return f"""use std.lock.Lock
use std.refs.Ref
use std.task.Channel
use std.box.Box

trait Shares {{ fn n(self) -> u32 }}
struct Held {{ n: u32, inner: Lock<String> }}
impl Shares for Held {{ fn n(self) -> u32 {{ self.n }} }}
trait Below {{ type Other: Owned
    fn other(self) -> Self.Other needs Alloc }}
trait Conv<K> {{ type Out: Owned
    fn conv(self, k: K) -> Self.Out needs Alloc }}
trait Has {{ type Inner: Owned
    fn inner(self) -> Self.Inner needs Alloc }}
trait Part: Below + Owned {{ type View: Owned + Has
    type Free
    fn make(self) -> Self.View needs Alloc
    fn free(self) -> Self.Free needs Alloc }}
trait Program: Owned {{ fn number(self) -> usize }}
{declared}
struct Hosted<C: {bound}>{where} {{ value: {held} }}
impl<C: {bound}> Program for Hosted<C>{where} {{ fn number(self) -> usize {{ 2 }} }}
{fns}
struct One {{}}
struct Plain {{ n: u32 }}
impl Has for Plain {{ type Inner = {ty if kind == "of its type" else "u32"}
    fn inner(self) -> {ty if kind == "of its type" else "u32"} needs Alloc {{ {made if kind == "of its type" else "1"} }} }}
{"" if kind != "own" else f"struct Own {{ x: {ty} }}" + chr(10) + "impl Has for Own { type Inner = u32" + chr(10) + "    fn inner(self) -> u32 { 1 } }"}
impl Below for One {{ type Other = {ty if kind == "of a trait above" else "u32"}
    fn other(self) -> {ty if kind == "of a trait above" else "u32"} needs Alloc {{ {made if kind == "of a trait above" else "1"} }} }}
impl Conv<u8> for One {{ type Out = {ty if kind == "of a trait with a type" else "u32"}
    fn conv(self, k: u8) -> {ty if kind == "of a trait with a type" else "u32"} needs Alloc {{ {made if kind == "of a trait with a type" else "1"} }} }}
impl Conv<u16> for One {{ type Out = Lock<String>
    fn conv(self, k: u16) -> Lock<String> needs Alloc {{ Lock.new("abc".to_string()) }} }}
impl Part for One {{ type View = {"Own" if kind == "own" else "Plain"}
    type Free = {ty if kind == "promised by the function" else "u32"}
    fn make(self) -> {"Own" if kind == "own" else "Plain"} needs Alloc {{ {f"Own {{ x: {made} }}" if kind == "own" else "Plain { n: 1 }"} }}
    fn free(self) -> {ty if kind == "promised by the function" else "u32"} needs Alloc {{ {made if kind == "promised by the function" else "1"} }} }}
fn main() needs Out, Io {{
    provide Alloc = Heap {{}}
    {calls}
}}
"""


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(*case))
    got = subprocess.run([DREAM, "run", "--debug", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"error (E\d+): (.*)", said)
    if any(c[0] == "E0505" for c in codes) and all(c[0].startswith("E05") for c in codes):
        kind = "refused"
    elif codes:
        kind = "no program"
    else:
        kind = "runs" if got.returncode == 0 and got.stdout.strip() == b"2" else "breaks"
    if kind == "runs":
        path.unlink()
    return i, case, kind, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    all_ = [c for c in itertools.product(VIEWS, KINDS, HOLDERS, WAYS) if (os.environ.get("ABOUT") or "") in ", ".join(c)]
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    counts, wrong = collections.Counter(), []
    why = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, case, kind, said in pool.map(one, [(i, c) for i, c in enumerate(all_) if i % of == part]):
            shares = VIEWS[case[0]][2]
            counts["right" if shares is False else "shared" if shares else "not owned", kind] += 1
            if kind == "no program" and shares is not None:
                why[re.search(r"error (E\d+: .*)", said)[1][:110], case[1], case[3]] += 1
            may_be_refused = case[3] in ONLY_RIGHT_MAY_BE_REFUSED
            if kind == "breaks" or shares is not False and kind == "runs" or shares is False and kind == "refused" and not may_be_refused:
                wrong.append((i, case, kind, said))
    print({" ".join(k): n for k, n in sorted(counts.items())}, flush=True)
    for x, n in why.most_common(int(os.environ.get("SHOW") or 10)):
        print("   ", n, *x)
    for i, case, kind, said in wrong[:12]:
        print("WRONG", KEEP / f"{i}.dream", case, kind, said[:300])
    sys.exit(bool(wrong or why))


if __name__ == "__main__":
    main()
