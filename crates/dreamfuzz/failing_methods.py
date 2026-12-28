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
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-failing-methods-"))
MODES = (os.environ.get("DREAM_FUZZ_MODES") or "--debug --release --interp").split()
SIZE = 40

HEAD = """use std.alloc.Heap

"""
SAYS = {
    "a piece, tells": ("fn(Self.Piece) -> bool", "fn(String) -> bool", "say(self.a.clone())", "|p| p.len > 90", "bool"),
    "a text, tells": ("fn(String) -> bool", "fn(String) -> bool", "say(self.a.clone())", "|p| p.len > 90", "bool"),
    "a view, tells": ("fn(str) -> bool", "fn(str) -> bool", "say(self.a)", "|p| p.len > 90", "bool"),
    "nothing, gives a piece": ("fn() -> Self.Piece", "fn() -> String", "say()", "|| own.clone()", "text"),
    "a piece, gives a piece": ("fn(Self.Piece) -> Self.Piece", "fn(String) -> String", "say(self.a.clone())", '|p| "{p}, {own}"', "text"),
    "a view, gives a view": ("fn(str) -> str", "fn(str) -> str", "say(self.a)", "|p| if p.len > 90 { p } else { own }", "view"),
    "a view, gives it back": ("fn(p: str) -> str from p", "fn(p: str) -> str from p", "say(self.a)", "|p| p[1..]", "view"),
    "a view, none kept": ("fn(str)", "fn(str)", "say(self.a)", "|p| { _ = p.len }", "unit"),
}
KINDS = {
    "a text": ("enum X { No, Said(String) }", "match bad { No => 0, Said(t) => t.len }", {"bool": 'if C { X.No } else { X.Said("said {self.a}") }', "text": "X.Said(C)", "view": "X.Said(C.to_string())", "unit": '{ C; X.Said("said {self.a}") }'}),
    "a number": ("enum X { No, Code(usize) }", "match bad { No => 0, Code(n) => n }", {"bool": "if C { X.No } else { X.Code(7) }", "text": "X.Code(C.len)", "view": "X.Code(C.len)", "unit": "{ C; X.Code(7) }"}),
    "a list in a struct": ("struct X { held: Vec<String>, n: usize }", "{ var s = bad.n; for t in bad.held { s += t.len }; s }", {"bool": "X { held: [self.a.clone()], n: if C { 1 } else { 2 } }", "text": "X { held: [C, self.a.clone()], n: 3 }", "view": "X { held: [C.to_string()], n: 3 }", "unit": "{ C; X { held: [self.a.clone()], n: 3 } }"}),
    "a view of itself": ("enum X { No, At(str) }", "match bad { No => 0, At(t) => { var s = 0usize; for b in t.bytes() { s += b as usize }; s } }", {"bool": "if C { X.No } else { X.At(self.a) }", "unit": "{ C; X.At(self.a) }"}),
    "a view that the callback gave": ("enum X { No, At(str) }", "match bad { No => 0, At(t) => { var s = 0usize; for b in t.bytes() { s += b as usize }; s } }", {"view": "X.At(C)"}),
    "a view of a local": ("enum X { No, At(str) }", "match bad { No => 0, At(t) => { var s = 0usize; for b in t.bytes() { s += b as usize }; s } }", {"text": "{ let t: String = C; X.At(t) }", "view": "{ let t: String = C.to_string(); X.At(t) }", "bool": '{ let t: String = "{C} {self.a}"; X.At(t) }'}),
}
TOLD = {"concrete": None, "Owned": "type Bad: Owned", "open": "type Bad"}
WRAPS = {"itself": ("X", "Y", "bad"), "an option": ("Option<X>", "Option<Y>", "(if bad is Some(b) { let bad = b; SHOWN } else { 1 })"), "a pair": ("(X, usize)", "(Y, usize)", "{ let (bad, _) = bad; SHOWN }")}
BODIES = ("here", "in a function", "in a function, by a closure")
FROMS = ("", " from self", " from say", " from (self, say)")
CALLERS = ("the type", "generic")
AFTER = {"stays": "", "changes": 'q.a = "another text that needs a block {q.a.len}"; let _more = [1u8; 30]; '}


def cases():
    for says, kind, told, body, clause, caller, after, more in itertools.product(SAYS, KINDS, TOLD, BODIES, FROMS, CALLERS, AFTER, ("nothing", "a number", "a piece")):
        if SAYS[says][4] not in KINDS[kind][2] or "view" not in kind and (clause or after == "changes") and more != "nothing":
            continue
        yield says, kind, told, body, clause, caller, after, more


def program(k, case, way):
    says, kind, told, body, clause, caller, after, more = case
    declared, given, call, closure, gives = SAYS[says]
    enum, shown, ways = KINDS[kind]
    made = ways[gives].replace("C", "\0").replace("\0ode", "Code").replace("\0", call)
    outer = "Self.Bad" if TOLD[told] else "X"
    assoc = (TOLD[told] + "; ") if TOLD[told] else ""
    is_error = way == "error"
    side = {"nothing": ("", "", ""), "a number": (" -> usize", " -> usize", "; 3"), "a piece": (" -> Self.Piece", " -> String", '; ""')}[more]
    if is_error:
        gets, fails, ends = side, " fails ", side[2]
    else:
        gets, fails, ends = (" -> ", " -> ", ""), "", ""
    takes = re.sub(r"\bself\.a\b", "a", made)
    needs = " needs Alloc"

    def head(t, i):
        if is_error:
            return f"{gets[i]}{needs} fails {t}{clause}"
        return f" -> {t}{clause}{needs}"
    helper = ""
    if body == "here":
        text = f"let bad: X = {made}; {'if self.a.len > 0 { fail bad }' + ends if is_error else 'bad'}"
    else:
        its = clause.replace("self", "a")
        helper = f"fn ask(a: String, say: {given})" + (f"{needs} fails X{its} {{ let bad: X = {takes}; if a.len > 0 {{ fail bad }} }}\n" if is_error else f" -> X{its}{needs} {{ let bad: X = {takes}; bad }}\n")
        names = "" if "fn()" in given else "p"
        handed = "say" if body == "in a function" else f"|{names}| say({names})"
        text = f"ask(self.a, {handed})" + ("?" + ends if is_error else "")
    code = f"{enum}\ntrait S: Owned {{ type Piece: Owned; {assoc}fn run(mut self, say: {declared}){head(outer, 0)} }}\nstruct Q {{ a: String }}\n{helper}"
    code += f"impl S for Q {{ type Piece = String; {'type Bad = X; ' if TOLD[told] else ''}fn run(mut self, say: {given}){head('X', 1)} {{ {text} }} }}\n"
    code += f"@noinline fn shown(bad: X) -> usize {{ {shown} }}\n"
    piece = "T.Piece" if "Self.Piece" in declared else "String"
    if is_error:
        read = "(match got { Ok(_) => 0usize, Err(bad) => shown(bad) })"
        asked = "try q.run(F)"
    else:
        read, asked = "shown(got)", "q.run(F)"
    asked = asked.replace("F", closure)
    if caller == "generic":
        of = "X" if not TOLD[told] else "T.Bad"
        side_of = side[0].replace("Self.", "T.")
        if is_error:
            code += f"fn asks<T: S>(mut q: T, say: {declared.replace('Self.', 'T.')}){side_of}{needs} fails {of}{clause.replace('self', 'q')} {{ q.run(say)? }}\n"
        else:
            code += f"fn asks<T: S>(mut q: T, say: {declared.replace('Self.', 'T.')}) -> {of}{clause.replace('self', 'q')}{needs} {{ q.run(say) }}\n"
        asked = asked.replace("q.run(", "asks(mut q, ")
    code += f'fn all(){needs} -> usize {{ let own = "a text of its own"; var q = Q {{ a: "the text of the asked one" }}; let got = {asked}; {AFTER[after]}let n = {read}; n + q.a.len * 1000 }}\n'.replace("()" + needs + " -> usize", "() -> usize" + needs)
    code = code.replace("let own = \"a text of its own\"", 'let own: String = "a text of its own"')
    names = ["X", "S", "Q", "ask", "asks", "shown", "all"]
    for name in names:
        code = re.sub(rf"(?<![\w.]){name}(?!\w)", f"{name}{way[0]}{k}", code)
    return code, f"all{way[0]}{k}"


def value(case):
    says, kind, *_, after, _ = case
    a, own = "the text of the asked one", "a text of its own"
    gives = {"nothing, gives a piece": own, "a piece, gives a piece": f"{a}, {own}", "a view, gives a view": own, "a view, gives it back": a[1:]}.get(says)
    n = {"a text": len(gives if gives is not None else "said " + a), "a number": len(gives) if gives is not None else 7}.get(kind)
    if kind == "a list in a struct":
        n = 3 + len(gives) + (len(a) if SAYS[says][4] == "text" else 0) if gives is not None else len(a) + (3 if SAYS[says][4] == "unit" else 2)
    if n is None:
        n = sum((gives if kind != "a view of itself" else a).encode()) if gives is not None or kind == "a view of itself" else 0
    q = len(f"another text that needs a block {len(a)}") if after == "changes" else len(a)
    return n + q * 1000


def run(args, path):
    done = subprocess.run([DREAM, *args, str(path)], capture_output=True, text=True, errors="replace", timeout=170, env={**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text"})
    return done.returncode, done.stdout + done.stderr


def judge(item):
    name, group = item
    path = KEEP / f"{name}.dream"
    left = {(k, way): program(k, c, way) for k, c in group for way in ("error", "result")}
    of, refused = dict(group), {}
    while True:
        text, at = HEAD, []
        for key, (code, call) in left.items():
            start = text.count("\n") + 1
            text += code + f'test "{key[0]} {key[1]}" {{ provide Alloc = Heap {{}}; let n = {call}(); expect n == {value(of[key[0]])} }}\n'
            at.append((start, text.count("\n"), key))
        path.write_text(text + "fn main() {}\n")
        status, said = run(["check", "--no-cache"], path)
        found = {}
        for block in re.split(r"(?m)^(?=error\[)", said):
            if m := re.match(r"error\[(\w+)\]: (.*)\n\s*--> \S*?:(\d+):\d+", block):
                for a, b, key in at:
                    if a <= int(m[3]) <= b:
                        found.setdefault(key, f"{m[1]} {m[2]}")
        if status == 0:
            break
        if not found:
            return refused, [("WRONG", name, said[-600:])]
        refused.update(found)
        left = {k: v for k, v in left.items() if k not in found}
    faults = []
    for mode in MODES if left else []:
        status, said = run(["test", "--no-cache", mode], path)
        for block in re.split(r"(?m)^(?=FAILED )", said):
            if m := re.match(r"FAILED (\d+) (\w+)", block):
                faults.append(("WRONG", f"{path} {mode} {m[1]} {m[2]} {of[int(m[1])]}", block[:300]))
        if status not in (0, 1) or status and "FAILED" not in said:
            faults.append(("WRONG", f"{path} {mode} ends with {status}", said[-300:]))
    if not faults:
        path.unlink()
    return refused, faults


def main():
    every = list(enumerate(cases()))
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        k, case = every[int(sys.argv[2])]
        print(case, value(case))
        print(HEAD + "".join(program(k, case, way)[0] for way in ("error", "result")) + "fn main() {}")
        return
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    here = every[part::of]
    KEEP.mkdir(parents=True, exist_ok=True)
    jobs = [(f"{part}-{i}", here[i:i + SIZE]) for i in range(0, len(here), SIZE)]
    refused, faults = {}, []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, f in pool.map(judge, jobs):
            refused.update(r)
            faults += f
    apart = [(k, c) for k, c in here if ((k, "error") in refused) != ((k, "result") in refused)]
    print(f"{len(here)} methods, each with an error and with a result: {len(refused)} refused, {len(faults)} faults, {len(apart)} judged otherwise")
    for kind, name, what in faults[:8]:
        print(kind, name, what)
    for only in ("error", "result"):
        those = [(k, c) for k, c in apart if (k, only) in refused]
        for i in range(8 * bool(those)):
            print("only the", only, "is refused:", collections.Counter(c[i] for _, c in those).most_common(9))
        for (k, c) in those[:int(os.environ.get("SHOW") or 4)]:
            print("   ", k, c, refused[(k, only)])
    if os.environ.get("WHY"):
        for w, n in collections.Counter((way, re.sub(r"`[^`]*`", "..", x)[:110]) for (_, way), x in refused.items()).most_common(24):
            print(n, w)
    sys.exit(bool(faults or apart))


if __name__ == "__main__":
    main()
