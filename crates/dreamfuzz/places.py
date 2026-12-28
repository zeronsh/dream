import collections
import concurrent.futures as cf
import itertools
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM") or str(pathlib.Path(__file__).resolve().parents[2] / "target/fastrel/dream")
OLD = os.environ.get("OLD", "")
D = pathlib.Path(tempfile.gettempdir()) / "dreamfuzz-places"
MODES = ([], ["--release"], ["--interp"])

HEAD = """use std.box.Box

struct Heavy { name: String, n: usize, more: [usize; 5] }
struct Keep<T> { items: Vec<T>, n: usize }
struct Duo<T> { x: T, y: usize }
enum Way<T> { Here(T), Nowhere }
trait Act<T> { fn act(self, mut x: T) needs Alloc }
trait Look<T> { fn look(self, x: T) -> usize }
trait Give<T> { fn give(mut self) -> Option<mut T> }
struct Doer<T> { f: move fn(mut T) needs Alloc }
struct Seer<T> { f: move fn(T) -> usize }
impl<T> Act<T> for Doer<T> { fn act(self, mut x: T) needs Alloc { (self.f)(mut x) } }
impl<T> Look<T> for Seer<T> { fn look(self, x: T) -> usize { (self.f)(x) } }
impl<T> Give<T> for Keep<T> { fn give(mut self) -> Option<mut T> from self { self.items.first_mut() } }
service Visit<T> { fn visit(mut x: T) needs Alloc }
struct Visitor<T> { f: move fn(mut T) needs Alloc }
impl<T> Visit<T> for Visitor<T> { fn visit(self, mut x: T) needs Alloc { (self.f)(mut x) } }
fn heavy(n: usize) -> Heavy needs Alloc { Heavy { name: "a text of {n}", n, more: [n; 5] } }
const ROWS: [[usize]] = [[100, 1, 2], [200, 1], [300, 5, 6, 7]]
fn each<T>(mut l: [T], f: fn(mut T)) { for mut y in mut l { f(mut y) } }
fn sum<T>(l: [T], f: fn(T) -> usize) -> usize { var s = 0usize; for y in l { s += f(y) }; s }
fn on<T>(mut x: T, f: fn(mut T)) { f(mut x) }
"""


class Kind:
    def __init__(self, t, var, put, read, change, final, is_place):
        self.t, self.var, self.put, self.read, self.change, self.final, self.is_place = t, var, put, read, change, final, is_place


SWAP = {k: f"ROWS[{k // 100 - 1}]" for k in (100, 200, 300)}
KINDS = {
    "number": Kind("usize", "var {v} = {n}usize", "{v}", "{p}", "{p} += {k}", "{v}", False),
    "place of a number": Kind("mut usize", "var {v} = {n}usize", "mut {v}", "{p}", "{p} += {k}", "{v}", True),
    "place of a slice": Kind("mut [usize]", "var {v} = [{n}usize, 1, 2]", "mut {v}[..]", "{p}[0]", "{p}[0] += {k}", "{v}[0]", True),
    "place of a struct": Kind("mut Heavy", "var {v} = heavy({n})", "mut {v}", "{p}.n", "{p}.n += {k}", "{v}.n", True),
    "place of a string": Kind("mut String", 'var {v} = "x".repeat({n})', "mut {v}", "{p}.len", '{p}.push_str("x".repeat({k}))', "{v}.len", True),
    "place of an option": Kind("mut Option<usize>", "var {v}: Option<usize> = Some({n})", "mut {v}", "(if {p} is Some(q) {{ q }} else {{ 0 }})", "{{ if {p} is Some(mut q) {{ q += {k} }} }}", "if {v} is Some(q) {{ q }} else {{ 0 }}", True),
    "option of a place": Kind("Option<mut usize>", "var {v} = {n}usize", "Some(mut {v})", "(if {p} is Some(q) {{ q }} else {{ 0 }})", "{{ if {p} is Some(mut q) {{ q += {k} }} }}", "{v}", True),
    "slice": Kind("[usize]", "let {v} = [{n}usize, 1, 2]", "{v}[..]", "{p}[0]", "{p} = {rows}", "{v}[0]", False),
    "view": Kind("view Heavy", "let {v} = heavy({n})", "{v}", "{p}.n", "{p} = {other}", "{v}.n", False),
    "option of a view": Kind("Option<view Heavy>", "let {v} = heavy({n})", "Some({v})", "(if {p} is Some(q) {{ q.n }} else {{ 0 }})", "{p} = Some({other})", "{v}.n", False),
    "text": Kind("str", 'let {v} = "x".repeat({n})', "{v}.as_str()", "{p}.len", '{p} = {text}', "{v}.len", False),
}

ALL, FIRST, LAST = "all", "first", "last"
WAYS = {
    "each": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { for mut y in mut l { f(mut y) } }", "", ALL),
    "slice": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { each(mut l[..], f) }", "", ALL),
    "slice, lent on": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { each(mut l[..], |mut y| f(mut y)) }", "", ALL),
    "index": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { f(mut l[0]) }", "", FIRST),
    "index of a slice": ("fn at<T>(mut l: [T], f: fn(mut T)) requires l.len > 0 { f(mut l[0]) }\nfn go<T>(mut l: Vec<T>, f: fn(mut T)) requires l.len > 0 { at(mut l[..], f) }", "", FIRST),
    "passed on": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { for mut y in mut l { on(mut y, f) } }", "", ALL),
    "passed on, lent on": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { for mut y in mut l { on(mut y, |mut z| f(mut z)) } }", "", ALL),
    "iter_mut": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { for mut y in mut l.iter_mut() { f(mut y) } }", "", ALL),
    "iter_mut, each": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { l.iter_mut().each(|mut y| { f(mut y) }) }", "", ALL),
    "first_mut": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { if l.first_mut() is Some(mut y) { f(mut y) } }", "", FIRST),
    "last_mut": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) { if l.last_mut() is Some(mut y) { f(mut y) } }", "", LAST),
    "popped": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) needs Alloc { if l.pop() is Some(mut y) { f(mut y); l.push(move y) } }", "", LAST),
    "own yields": ("fn all<T>(mut l: Vec<T>) -> Iter<mut T> { for mut y in mut l { yield y } }\nfn go<T>(mut l: Vec<T>, f: fn(mut T)) { for mut y in all(mut l) { f(mut y) } }", "", ALL),
    "own result": ("fn head<T>(mut l: Vec<T>) -> mut T requires l.len > 0 { l[0] }\nfn go<T>(mut l: Vec<T>, f: fn(mut T)) requires l.len > 0 { f(mut head(mut l)) }", "", FIRST),
    "option of a place": ("fn head<T>(mut l: Vec<T>) -> Option<mut T> { l.first_mut() }\nfn go<T>(mut l: Vec<T>, f: fn(mut T)) { if head(mut l) is Some(mut y) { f(mut y) } }", "", FIRST),
    "owned callback": ("fn go<T>(mut l: Vec<T>, f: move fn(mut T)) { for mut y in mut l { f(mut y) } }", "move @", ALL),
    "callback with a number": ("fn go<T>(mut l: Vec<T>, f: fn(usize, mut T)) { var i = 0usize; for mut y in mut l { f(i, mut y); i += 1 } }", "_, ", ALL),
    "callback with a result": ("fn go<T>(mut l: Vec<T>, f: fn(mut T) -> usize) -> usize { var s = 0usize; for mut y in mut l { s = s +% f(mut y) }; s }", "RESULT", ALL),
    "trait": ("fn go<T, A: Act<T>>(mut l: Vec<T>, a: A) needs Alloc { for mut y in mut l { a.act(mut y) } }", "Doer<TYPE> { f: move @ }", ALL),
    "any": ("fn go<T>(mut l: Vec<T> from a, a: any Act<T>) needs Alloc { for mut y in mut l { a.act(mut y) } }", "Doer<TYPE> { f: move @ }", ALL),
    "field": ("fn go<T>(mut l: Vec<T>, a: Doer<T>) needs Alloc { for mut y in mut l { (a.f)(mut y) } }", "Doer<TYPE> { f: move @ }", ALL),
    "boxed": ("fn go<T>(mut l: Vec<T> from a, a: Box<any Act<T>>) needs Alloc { for mut y in mut l { a.act(mut y) } }", "Box.new(Doer<TYPE> { f: move @ })", ALL),
    "service": ("fn go<T>(mut l: Vec<T>) needs Visit<T>, Alloc { for mut y in mut l { Visit<T>.visit(mut y) } }", "SERVICE", ALL),
}
WHOLE = {
    "whole slice": ("fn go<T>(mut l: Vec<T>, f: fn(mut [T])) { f(mut l[..]) }", "|mut w| { if w.len > 0 { @w[0]@ } }", FIRST),
    "whole list": ("fn go<T>(mut l: Vec<T>, f: fn(mut Vec<T>)) { f(mut l) }", "|mut w| { if w.len > 0 { @w[0]@ } }", FIRST),
    "whole list, loop": ("fn go<T>(mut l: Vec<T>, f: fn(mut Vec<T>)) { f(mut l) }", "|mut w| { for mut x in mut w { @x@ } }", ALL),
    "option of T": ("fn go<T>(mut l: Vec<T>, f: fn(mut Option<T>)) needs Alloc { var o = l.pop(); f(mut o); if move o is Some(y) { l.push(move y) } }", "|mut w| { if w is Some(mut x) { @x@ } }", LAST),
    "option of a place of T": ("fn go<T>(mut l: Vec<T>, f: fn(mut Option<mut T>)) { var o = l.first_mut(); f(mut o) }", "|mut w| { if w is Some(mut x) { @x@ } }", FIRST),
    "struct": ("fn go<T>(mut l: Vec<T>, f: fn(mut Duo<T>)) needs Alloc { if l.pop() is Some(y) { var d = Duo { x: move y, y: 3 }; f(mut d); l.push(move d.x) } }", "|mut w| { @w.x@ }", LAST),
    "enum": ("fn go<T>(mut l: Vec<T>, f: fn(mut Way<T>)) needs Alloc { if l.pop() is Some(y) { var d = Way.Here(move y); f(mut d); if move d is Here(z) { l.push(move z) } } }", "|mut w| { if w is Here(mut x) { @x@ } }", LAST),
    "tuple": ("fn go<T>(mut l: Vec<T>, f: fn(mut (usize, T))) needs Alloc { if l.pop() is Some(y) { var d = (3usize, move y); f(mut d); l.push(move d.1) } }", "|mut w| { @w.1@ }", LAST),
    "keep": ("fn go<T>(mut l: Vec<T>, f: fn(mut Keep<T>)) needs Alloc { var k = Keep { items: replace(mut l, []), n: 1 }; f(mut k); l = replace(mut k.items, []) }", "|mut w| { for mut x in mut w.items { @x@ } }", ALL),
    "given by a trait": ("fn first<T, G: Give<T>>(mut g: G, f: fn(mut T)) { if g.give() is Some(mut y) { f(mut y) } }\nfn go<T>(mut l: Vec<T>, f: fn(mut T)) needs Alloc { var k = Keep { items: replace(mut l, []), n: 1 }; first(mut k, f); l = replace(mut k.items, []) }", "", FIRST),
    "map": ("fn go<T>(mut l: Vec<T>, f: fn(mut T)) needs Alloc { var m: Map<usize, T> = Map.new(); while l.pop() is Some(y) { m.insert(l.len, move y) }; for mut y in mut m.values_mut() { f(mut y) }; for i in 0..m.len { if m.remove(i) is Some(y) { l.push(move y) } } }", "", ALL),
    "callback makes the next": ("fn go<T>(mut l: Vec<T>, f: fn(move T) -> T) needs Alloc { if l.pop() is Some(y) { l.push(f(move y)) } }", "|move w| { var x = move w; @x@; move x }", LAST),
}
READS = {
    "sum": ("fn see<T>(l: Vec<T>, f: fn(T) -> usize) -> usize { sum(l[..], f) }", "@"),
    "sum, lent on": ("fn see<T>(l: Vec<T>, f: fn(T) -> usize) -> usize { sum(l[..], |x| f(x)) }", "@"),
    "map": ("fn see<T>(l: Vec<T>, f: fn(T) -> usize) -> usize { l.iter().map(|x| f(x)).sum() }", "@"),
    "map, handed on": ("fn see<T>(l: Vec<T>, f: fn(T) -> usize) -> usize { l.iter().map(f).sum() }", "@"),
    "trait": ("fn see<T, L: Look<T>>(l: Vec<T>, f: L) -> usize { var s = 0usize; for y in l { s += f.look(y) }; s }", "Seer<TYPE> { f: move @ }"),
    "any": ("fn see<T>(l: Vec<T>, f: any Look<T>) -> usize { var s = 0usize; for y in l { s += f.look(y) }; s }", "Seer<TYPE> { f: move @ }"),
    "fold": ("fn see<T>(l: Vec<T>, f: fn(usize, T) -> usize) -> usize { l.iter().fold(0, |s, x| f(s, x)) }", "FOLD"),
}


def program(kind, steps, seen, seed):
    r = random.Random(seed)
    k = KINDS[kind]
    v = [r.randrange(1, 9), r.randrange(11, 19)]
    held = v[:]
    out, body = [HEAD], []
    for i, n in enumerate(v):
        body.append("    " + k.var.format(v=f"v{i}", n=n))
    body += ["    let o = heavy(77)", "    if true {", f"        var l: Vec<{k.t}> = []"]
    body += [f"        l.push({k.put.format(v=f'v{i}')})" for i in range(2)]
    says = []
    for i, way in enumerate(steps):
        text, arg, which = {**WAYS, **WHOLE}[way]
        out.append(re.sub(r"\b(go|at|all|head|first)\b(?=[<(])", rf"\g<1>_{i}", text))
        amount = r.choice((100, 200, 300))
        with_ = {"heavy": 77, "text": 5}
        change = lambda p: k.change.format(p=p, k=amount, rows=SWAP[amount], other="o", text='"five!"')
        if arg == "RESULT":
            f = f"|mut p| {{ {change('p')}; {k.read.format(p='p')} }}"
        elif arg.startswith("|"):
            before, p, after = arg.split("@")
            f = before + change(p) + after
        elif arg == "SERVICE":
            f = f"|mut p| {{ {change('p')} }}"
        else:
            f = f"|{arg if arg == '_, ' else ''}mut p| {{ {change('p')} }}"
            if "@" in arg:
                f = arg.replace("TYPE", k.t).replace("@", f)
        now = {"slice": amount, "view": 77, "option of a view": 77, "text": 5}.get(kind)
        for j in {ALL: (0, 1), FIRST: (0,), LAST: (1,)}[which]:
            held[j] = held[j] + amount if now is None else now
            if k.is_place:
                v[j] = held[j]
        if arg == "RESULT":
            body.append(f"        Out.print(\"{{go_{i}(mut l, {f})}} \")")
            says.append(sum(held))
        elif arg == "SERVICE":
            body.append(f"        if true {{ provide Visit<{k.t}> = Visitor<{k.t}> {{ f: move {f} }}; go_{i}(mut l) }}")
        else:
            body.append(f"        go_{i}(mut l, {f})")
    text, arg = READS[seen]
    out.append(text)
    look = f"|p| {k.read.format(p='p')}"
    look = f"|s, p| s + {k.read.format(p='p')}" if arg == "FOLD" else arg.replace("TYPE", k.t).replace("@", look)
    body.append(f"        Out.print(\"{{see(l, {look})}} \")")
    says.append(sum(held))
    body.append("    }")
    body.append(f"    Out.println(\"{{{k.final.format(v='v0')}}} {{{k.final.format(v='v1')}}} {{o.n}}\")")
    says += v + [77]
    out.append("fn main() needs Out, Alloc {\n" + "\n".join(body) + "\n}\n")
    return "\n".join(out), " ".join(map(str, says))


def cases(first, count):
    every = [(k, (w,), s) for k in KINDS for w, s in itertools.product({**WAYS, **WHOLE}, ("sum",))]
    every += [(k, ("each",), s) for k in KINDS for s in READS]
    for seed in range(first, first + count):
        if seed < len(every):
            yield seed, every[seed]
        else:
            r = random.Random(seed)
            yield seed, (r.choice(list(KINDS)), tuple(r.choice(list(WAYS) + list(WHOLE)) for _ in range(r.randrange(2, 4))), r.choice(list(READS)))


def run(dream, path, mode):
    try:
        x = subprocess.run([dream, "run", "--accept-assume", *mode, str(path)], capture_output=True, text=True, errors="replace", timeout=60, stdin=subprocess.DEVNULL)
    except subprocess.TimeoutExpired:
        return "timeout", ""
    code = re.search(r"error (E\d+): ([^\n]*)", x.stderr)
    return (code[1], code[2]) if code else (x.returncode, x.stdout.strip() if x.returncode == 0 else x.stderr.strip()[:160])


def judge(case):
    seed, (kind, steps, seen) = case
    text, right = program(kind, steps, seen, seed)
    path = D / f"p{seed}.dream"
    path.write_text(text)
    for mode in MODES:
        code, said = run(DREAM, path, mode)
        if str(code).startswith("E"):
            path.unlink()
            return seed, kind, steps, seen, "refused", (code, said)
        if code != 0 or said != right:
            return seed, kind, steps, seen, "WRONG", (mode, code, said, right)
    path.unlink()
    return seed, kind, steps, seen, "agreed", None


def main():
    first, count, jobs = (int(x) for x in (sys.argv[1:] + ["0", "700", str(os.cpu_count())][len(sys.argv) - 1:]))
    D.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(jobs) as pool:
        all_ = list(pool.map(judge, cases(first, count)))
    print(dict(collections.Counter(x[4] for x in all_)))
    refused = collections.defaultdict(list)
    for seed, kind, steps, seen, how, why in all_:
        if how == "refused" and len(steps) == 1:
            refused[steps[0] if steps[0] != "each" else f"read by {seen}", why[0], re.sub(r"`[^`]*`", "`_`", why[1])[:110]].append(kind)
    for k, kinds in sorted(refused.items(), key=lambda x: -len(x[1])):
        print(len(kinds), *k, "|", ", ".join(kinds))
    for x in [x for x in all_ if x[4] == "WRONG"]:
        print("WRONG", *x[:4], *x[5])
    sys.exit(any(x[4] == "WRONG" for x in all_))


if __name__ == "__main__":
    main()
