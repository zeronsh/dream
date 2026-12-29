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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-filled-"))
JOBS = int(os.environ.get("JOBS") or 4)

NEW = 'Lock.new("start".to_string())'
PUT = '.change(|mut p| { p = "abc and more {n}".to_string() })'
SHOW = ".read(|t| Out.println(t))"
TYPES = {
    "lock": ("Lock<String>", NEW, "view" + PUT, "view" + SHOW),
    "list": ("Vec<Lock<String>>", "{ var v: Vec<Lock<String>> = []; v.push(" + NEW + "); v }", "view[0]" + PUT, "view[0]" + SHOW),
    "struct": ("Held", "Held { n: 1, inner: " + NEW + " }", "view.inner" + PUT, "view.inner" + SHOW),
    "tuple": ("(u32, Lock<String>)", "(1, " + NEW + ")", "view.1" + PUT, "view.1" + SHOW),
    "box": ("Box<Held>", "Box.new(Held { n: 1, inner: " + NEW + " })", "view.inner" + PUT, "view.inner" + SHOW),
    "channel": ("Channel<String>", "Channel<String>.new(4)", '_ = view.send("abc and more {n}".to_string()) catch { _ => {} }', "if view.receive_now() is Some(t) { Out.println(t) }"),
}
METHODS = """fn make(self) -> {v} needs Alloc
    fn fill(self, view: {v} from Alloc, n: usize) needs Alloc
    fn read(self, view: {v}) needs Out"""
BODIES = """fn make(self) -> {t} needs Alloc {{ {new} }}
    fn fill(self, view: {t} from Alloc, n: usize) needs Alloc {{ {put} }}
    fn read(self, view: {t}) needs Out {{ {show} }}"""
OPEN = METHODS.format(v="Self.View")
GIVEN = {
    "associated type": (f"trait Part: Owned {{ type View: Owned\n    {OPEN} }}", "impl Part for One {{ type View = {t}\n    BODIES }}", "C: Part", "C.View", "part", ""),
    "associated type with a default": (f"trait Part: Owned {{ type View: Owned = TYPE\n    {OPEN} }}", "impl Part for One {{ BODIES }}", "C: Part", "C.View", "part", ""),
    "of a trait above": (f"trait Above: Owned {{ type View: Owned\n    {OPEN} }}\ntrait Part: Above {{ fn n(self) -> u32 }}", "impl Above for One {{ type View = {t}\n    BODIES }}\nimpl Part for One {{ fn n(self) -> u32 {{ 1 }} }}", "C: Part", "C.View", "part", ""),
    "filled by a trait below": ("trait Above: Owned { type View: Owned }\n" + f"trait Part: Above {{ {OPEN} }}", "impl Above for One {{ type View = {t} }}\nimpl Part for One {{ BODIES }}", "C: Part", "C.View", "part", ""),
    "parameter of the trait": ("trait Part<V>: Owned { " + METHODS.format(v="V") + " }", "impl Part<{t}> for One {{ BODIES }}", "V: Owned, C: Part<V>", "V", "part", ""),
    "parameter and associated type": (f"trait Part<K>: Owned {{ type View: Owned\n    {OPEN} }}", "impl Part<u8> for One {{ type View = {t}\n    BODIES }}", "C: Part<u8>", "C.View", "part", ""),
    "of an associated type": (f"trait In: Owned {{ type View: Owned\n    {OPEN} }}\ntrait Part: Owned {{ type Deep: In\n    fn deep(self) -> Self.Deep }}", "struct Two {{}}\nimpl In for Two {{ type View = {t}\n    BODIES }}\nimpl Part for One {{ type Deep = Two\n    fn deep(self) -> Two {{ Two {{}} }} }}", "C: Part", "C.Deep.View", "part.deep()", ""),
    "promised by where": ("trait Part: Owned { type View\n    " + OPEN + " }", "impl Part for One {{ type View = {t}\n    BODIES }}", "C: Part", "C.View", "part", " where C.View: Owned"),
    "not owned": ("trait Part: Owned { type View\n    " + OPEN + " }", "impl Part for One {{ type View = {t}\n    BODIES }}", "C: Part", "C.View", "part", ""),
}
HELD = {
    "itself": ("{v}", "{e}", "{x}", ""),
    "list": ("Vec<{v}>", "{{ var all: Vec<{v}> = []; all.push({e}); all }}", "{x}[0]", ""),
    "box": ("Box<Keep<{v}>>", "Box.new(Keep {{ n: 1, x: {e} }})", "{x}.x", ""),
    "struct": ("Keep<{v}>", "Keep {{ n: 1, x: {e} }}", "{x}.x", ""),
    "tuple": ("(u32, {v})", "(1, {e})", "{x}.1", ""),
    "array": ("[{v}; 1]", "[{e}]", "{x}[0]", ""),
    "list of structs": ("Vec<Keep<{v}>>", "{{ var all: Vec<Keep<{v}>> = []; all.push(Keep {{ n: 1, x: {e} }}); all }}", "{x}[0].x", ""),
}
LATER = "let held: HELDONE = MADEONE\n    let one = One {}\n    CALL\n    Out.println(\"{clutter(3)}\")\n    one.USEONE.read(ATHELD)"
OBJECT = "trait Program{o} {{ fn go(self{f}, n: usize) needs Alloc }}\nstruct Hosted<GENERIC>WHERE {{ part: C, held: HELD }}\nimpl<GENERIC> Program for Hosted<ARGS>WHERE {{ fn go(self{f}, n: usize) needs Alloc {{ let part = self.part\n    PART.fill(ATSELF, n) }} }}\n"
WRONG = {
    "directly": ("fn work<GENERIC>(part: C, held: HELD)WHERE { provide Alloc = Heap {}\n    PART.fill(AT, 5) }", "work(one, held)"),
    "through a function": ("fn on<GENERIC>(part: C, held: HELD from Alloc)WHERE needs Alloc { PART.fill(AT, 5) }\nfn work<GENERIC>(part: C, held: HELD)WHERE { provide Alloc = Heap {}\n    on(part, held) }", "work(one, held)"),
    "through a silent function": ("fn on<GENERIC>(part: C, held: HELD)WHERE needs Alloc { PART.fill(AT, 5) }\nfn work<GENERIC>(part: C, held: HELD)WHERE { provide Alloc = Heap {}\n    on(part, held) }", "work(one, held)"),
    "called with the type": ("fn on<GENERIC>(part: C, held: HELD from Alloc)WHERE needs Alloc { PART.fill(AT, 5) }", "{ provide Alloc = Heap {}\n    on(one, held) }"),
    "closure": ("fn work<GENERIC>(part: C, held: HELD)WHERE { provide Alloc = Heap {}\n    let f = || PART.fill(AT, 5)\n    f() }", "work(one, held)"),
    "part of it": ("fn work<GENERIC>(part: C, held: HELD)WHERE { provide Alloc = Heap {}\n    let view = AT\n    PART.fill(view, 5) }", "work(one, held)"),
    "made outside of the block": ("fn work<GENERIC>(part: C)WHERE needs Alloc, Out { let held: HELD = MADE\n    { provide Alloc = Heap {}\n    PART.fill(AT, 5) }\n    Out.println(\"{clutter(2)}\")\n    PART.read(AT) }", "work(one)"),
    "given out": ("fn work<GENERIC>(part: C) -> HELDWHERE needs Alloc { let held: HELD = MADE\n    { provide Alloc = Heap {}\n    PART.fill(AT, 5) }\n    held }", "let held = work(one)"),
    "method": ("struct Way<GENERIC>WHERE { part: C, held: HELD }\nimpl<GENERIC> Way<ARGS>WHERE { fn go(self) { provide Alloc = Heap {}\n    let part = self.part\n    PART.fill(ATSELF, 5) } }\nfn work<GENERIC>(move part: C, move held: HELD)WHERE needs Alloc, Out { let way: Way<ARGS> = Way { move part, move held }\n    way.go()\n    Out.println(\"{clutter(2)}\")\n    let part = way.part\n    PART.read(ATWAY) }", "work(One {}, MADEONE)"),
    "object, owned": (OBJECT.format(o=": Owned", f=" from Alloc") + "fn work(p: any Program) { provide Alloc = Heap {}\n    p.go(5) }", "HOSTED\n    work(hosted)"),
    "object, not owned": (OBJECT.format(o="", f=" from Alloc") + "fn work(p: any Program) { provide Alloc = Heap {}\n    p.go(5) }", "HOSTED\n    work(hosted)"),
    "object, silent": (OBJECT.format(o="", f="") + "fn work(p: any Program) { provide Alloc = Heap {}\n    p.go(5) }", "HOSTED\n    work(hosted)"),
    "bound": (OBJECT.format(o="", f=" from Alloc") + "fn work<P: Program>(p: P) { provide Alloc = Heap {}\n    p.go(5) }", "HOSTED\n    work(hosted)"),
}
RIGHT = {
    "same alloc": ("fn work<GENERIC>(part: C, held: HELD from Alloc)WHERE needs Alloc { PART.fill(AT, 5) }", "work(one, held)"),
    "same alloc, through a function": ("fn on<GENERIC>(part: C, held: HELD from Alloc)WHERE needs Alloc { PART.fill(AT, 5) }\nfn work<GENERIC>(part: C, held: HELD from Alloc)WHERE needs Alloc { on(part, held) }", "work(one, held)"),
    "made and filled": ("fn work<GENERIC>(part: C)WHERE needs Out { provide Alloc = Heap {}\n    let held: HELD = MADE\n    PART.fill(AT, 5)\n    PART.read(AT) }", "work(one)"),
    "made and filled by the caller": ("fn work<GENERIC>(part: C)WHERE needs Alloc, Out { let held: HELD = MADE\n    PART.fill(AT, 5)\n    PART.read(AT) }", "work(one)"),
    "made, filled and given out": ("fn work<GENERIC>(part: C) -> HELDWHERE needs Alloc { let held: HELD = MADE\n    PART.fill(AT, 5)\n    held }", "let held = work(one)"),
    "only read": ("fn work<GENERIC>(part: C, held: HELD)WHERE needs Out { provide Alloc = Heap {}\n    PART.read(AT) }", "one.USEONE.fill(ATHELD, 5)\n    work(one, held)"),
    "with the type itself": ("", "one.USEONE.fill(ATHELD, 5)"),
}
READS_ITSELF = {"made outside of the block", "method", "made and filled", "made and filled by the caller"}
GIVES_OUT = {"given out", "made, filled and given out"}


def program(kind, given, held, way, is_right):
    ty, new, put, show = TYPES[kind]
    trait_, impl, generic, view, use, where = GIVEN[given]
    holds, made, at, _ = HELD[held]
    body, call = (RIGHT if is_right else WRONG)[way]
    args = ", ".join(x.split(":")[0].strip() for x in re.split(r", (?=[A-Z]:)", generic))
    of_one = use.replace("part", "one", 1)[3:]
    one = lambda text: text.replace("one.USEONE", "one" + of_one)
    is_param = "V: Owned" in generic
    host = f"Hosted<{ty}, One>" if is_param else "Hosted<One>"
    hosted = f"let hosted: {host} = Hosted {{ part: One {{}}, held: MADEONE }}"
    main = LATER if way not in READS_ITSELF else "let one = One {}\n    CALL"
    if way in GIVES_OUT:
        main = "let one = One {}\n    CALL\n    Out.println(\"{clutter(3)}\")\n    one.USEONE.read(ATHELD)"
    if "HOSTED" in call:
        main = "let one = One {}\n    CALL\n    Out.println(\"{clutter(3)}\")\n    one.USEONE.read(ATHOSTED)"
    main = main.replace("CALL", call).replace("HOSTED\n", hosted + "\n")
    text = f"{trait_}\n{impl.format(t=ty)}\n{body}\n".replace("BODIES", BODIES.format(t=ty, new=new, put=put, show=show)).replace("TYPE", ty)
    if kind == "channel":
        text = re.sub(r"\)(\w*) \{ (provide|let|PART|p\.|on\()", r")\1 needs Io { \2", text).replace("needs Alloc", "needs Alloc, Io").replace("needs Out", "needs Out, Io")
    pairs = [("ATHOSTED", at.format(x="hosted.held")), ("ATHELD", at.format(x="held")), ("ATSELF", at.format(x="self.held")), ("ATWAY", at.format(x="way.held")), ("MADEONE", made.format(v=ty, e="One {}" + of_one + ".make()")), ("HELDONE", holds.format(v=ty)), ("GENERIC", generic), ("WHERE", where), ("ARGS", args), ("HELD", holds.format(v=view)), ("MADE", made.format(v=view, e=use + ".make()")), ("PART", use), ("AT", at.format(x="held"))]
    out = text + "@@MAIN@@"
    main = one(main)
    for a, b in pairs:
        out, main = out.replace(a, b), main.replace(a, b)
    return f"""use std.lock.Lock
use std.task.Channel
use std.box.Box

struct Held {{ n: u32, inner: Lock<String> }}
struct Keep<T> {{ n: u32, x: T }}
struct One {{}}
{out.replace("@@MAIN@@", "")}
@noinline
fn clutter(n: usize) -> usize {{
    var sum = 0
    for k in 0..20 {{
        provide Alloc = Heap {{}}
        var all: Vec<String> = []
        for i in 0..20 {{ all.push("zzzz zzzz {{i}} {{k}} {{n}}".to_string()) }}
        sum += all[7].len
    }}
    sum
}}
fn main() needs Alloc, Out, Io {{
    {main}
}}
"""


def one(job):
    i, case = job
    path = KEEP / f"{i}.dream"
    path.write_text(program(*case))
    got = subprocess.run([DREAM, "run", "--interp", "--no-cache", str(path)], capture_output=True, stdin=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_CLOSES": "always"})
    said = (got.stdout + got.stderr).decode(errors="replace")
    codes = re.findall(r"error (E\d+): (.*)", said)
    if codes:
        kind = "refused" if any(c[0].startswith("E05") for c in codes) and all(c[0] in ("E0235", "E0240") or c[0].startswith("E05") for c in codes) or all(c[0].startswith("E05") or c[0] == "E0235" and "Owned" in c[1] for c in codes) else "no program"
    else:
        is_read = (b"abc and more 5" in got.stdout) if case[4] else got.stdout.strip().endswith(b"abc and more 5")
        kind = "runs" if got.returncode == 0 and is_read else "breaks"
    if kind == "runs":
        path.unlink()
    return i, case, kind, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    all_ = [(*c, w, False) for c in itertools.product(TYPES, GIVEN, HELD) for w in WRONG] + [(*c, w, True) for c in itertools.product(TYPES, GIVEN, HELD) for w in RIGHT]
    all_ = [c for c in all_ if (os.environ.get("ABOUT") or "") in ", ".join(c[:4])]
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    counts, why, wrong = collections.Counter(), collections.Counter(), []
    seen = collections.Counter()
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        for i, case, kind, said in pool.map(one, [(i, c) for i, c in enumerate(all_) if i % of == part]):
            side = "right" if case[4] else "wrong"
            counts[side, kind] += 1
            if kind != "runs" and (case[4] or kind != "refused"):
                first = re.search(r"error (E\d+: .*)", said)
                why[side, kind, case[3], (first[1] if first else said)[:120]] += 1
                seen[side, kind, case[3], (first[1] if first else said)[:120]] = i
            if kind == "breaks" or not case[4] and kind == "runs":
                wrong.append((i, case, kind, said))
    print({" ".join(k): n for k, n in sorted(counts.items())}, flush=True)
    for x, n in why.most_common(int(os.environ.get("SHOW") or 12)):
        print("   ", n, *x, seen[x])
    for i, case, kind, said in wrong[:8]:
        print("WRONG", KEEP / f"{i}.dream", case, kind, said[:200])
    sys.exit(bool(wrong or counts["right", "refused"] > counts["right", "runs"] // 4))


if __name__ == "__main__":
    main()
