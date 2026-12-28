import itertools
import os
import subprocess
import sys
import tempfile
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "1")

DREAM = os.environ.get("DREAM", "dream")

HEAD = """@derive(Debug, Clone)
struct Pair { name: String, rest: Vec<String> }

enum Problem { Bad }

fn text(n: usize) -> String
    needs Alloc
{
    "text number {n}"
}

fn maybe(n: usize) -> String?
    needs Alloc
{
    if n % 7 == 6 { None } else { Some(text(n)) }
}

fn pair(n: usize) -> Pair
    needs Alloc
{
    Pair { name: text(n), rest: [text(n + 1), text(n + 2)] }
}

fn checked(n: usize) -> String
    needs Alloc
    fails Problem
{
    if n % 5 == 4 { fail Bad }
    text(n)
}

fn eat(move s: String) -> usize
    needs Alloc
{
    s.len
}

fn pass(move s: String) -> String { move s }

fn trouble(n: usize) -> usize
    fails Problem
{
    if n % 3 == 2 { fail Bad }
    n
}

fn asks(move s: String, n: usize) -> usize
    needs Alloc
    fails Problem
{
    late(move s, trouble(n)?) + late(text(n), checked(n + 1)?.len)
}

fn builds(move s: String, n: usize) -> usize
    needs Alloc
    fails Problem
{
    let p = Pair { name: move s, rest: [text(n), checked(n)?, checked(n + 2)?] }
    p.name.len + p.rest.len
}

fn lists(move s: String, n: usize) -> usize
    needs Alloc
    fails Problem
{
    let all: Vec<String> = [move s, checked(n)?, checked(n + 1)?]
    all.len
}

fn pushes(move s: String, n: usize) -> usize
    needs Alloc
    fails Problem
{
    var all: Vec<Pair> = []
    all.push(Pair { name: move s, rest: [checked(n)?] })
    all.push(Pair { name: checked(n + 1)?, rest: [text(n), checked(n + 2)?] })
    all.len
}

fn yes(b: bool) -> bool { b }

fn hand<T>(move t: T, f: fn(move T) -> usize) -> usize { f(move t) }

fn hand_once<T>(move t: T, f: once fn(move T) -> usize) -> usize { f(move t) }

fn late(move s: String, n: usize) -> usize
    needs Alloc
{
    s.len + n
}

"""

BINDERS = {
    "let": "let s = text(n)\n{use}",
    "var": "var s = text(n)\ns.push('!')\n{use}",
    "again": "var s = text(n)\n{use}\ns = text(n + 1)\ntotal += s.len",
    "if_is": "if maybe(n) is Some(s) {{\n{use}\n}}",
    "if_is_else": "if maybe(n) is Some(s) {{\n{use}\n}} else {{ total += 1 }}",
    "while_is": "var k = n\nwhile maybe(k) is Some(s) {{\nk += 1\n{use}\n}}",
    "match": "match maybe(n) {{\nSome(s) => {{\n{use}\n}}\nNone => total += 2\n}}",
    "guard": "match maybe(n) {{\nSome(s) if s.len > 13 => {{\n{use}\n}}\nSome(s) => total += s.len\nNone => total += 2\n}}",
    "guard_asks": "match maybe(n) {{\nSome(s) if maybe(n + 1) is Some(t) && t.len > 13 => {{\n{use}\n}}\nSome(s) => total += s.len\nNone => total += 2\n}}",
    "guard_names": "match maybe(n) {{\nSome(s) if maybe(n + 1) is Some(t) => {{\ntotal += t.len\n{use}\n}}\nSome(s) => total += s.len\nNone => total += 2\n}}",
    "among": "let (p, s) = (pair(n), text(n))\ntotal += p.rest.len\n{use}",
    "nested_if": "if maybe(n) is Some(s) {{\nif maybe(n + 1) is Some(t) && t.len > 13 {{\n{use}\n}}\n}}",
    "let_else": "let s = maybe(n) else {{ return total }}\n{use}",
    "for": "let all: Vec<String> = [text(n), text(n + 1), text(n + 2)]\nfor s in all.into_iter() {{\n{use}\n}}",
    "field": "let p = pair(n)\nlet s = move p.name\ntotal += p.rest.len\n{use}",
    "taken_apart": "let Pair {{ name: s, rest }} = pair(n)\ntotal += rest.len\n{use}",
    "tuple": "let (s, t) = (text(n), text(n + 3))\ntotal += t.len\n{use}",
    "param": "total += inner(text(n), n)",
    "popped": "var all: Vec<String> = [text(n), text(n + 1), text(n + 2)]\nwhile all.pop() is Some(s) {{\n{use}\n}}",
    "closure": "total += hand((text(n), text(n + 3)), |(s, t)| {{\nvar total = t.len\n{use}\ntotal\n}})",
    "closure_rest": "total += hand((text(n), text(n + 3)), |(s, _)| {{\nvar total = 1usize\n{use}\ntotal\n}})",
    "closure_once": "total += hand_once((text(n + 3), text(n)), |(_, s)| {{\nvar total = 1usize\n{use}\ntotal\n}})",
    "closure_field": "total += hand(pair(n), |Pair {{ name: s, .. }}| {{\nvar total = 1usize\n{use}\ntotal\n}})",
    "closure_whole": "total += hand(text(n), |s| {{\nvar total = 1usize\n{use}\ntotal\n}})",
    "mapped": "let all: Vec<(String, String)> = [(text(n), text(n + 1)), (text(n + 2), text(n + 3))]\nfor k in all.into_iter().map(|(s, _)| {{\nvar total = 1usize\n{use}\ntotal\n}}) {{ total += k }}",
    "checked": "let s = try checked(n) else {{ return total }}\n{use}",
}

USES = {
    "none": "total += 1",
    "read": "total += s.len",
    "eat": "total += eat(move s)",
    "eat_if": "if n % 2 == 0 {{ total += eat(move s) }}",
    "eat_either": "if n % 2 == 0 {{ total += eat(move s) }} else {{ total += s.len }}",
    "push": "kept.push(move s)",
    "push_if": "if n % 3 != 0 {{ kept.push(move s) }}",
    "pass": "let t = pass(move s)\ntotal += t.len",
    "pass_eat": "total += eat(pass(move s))",
    "make": "let p = Pair {{ name: move s, rest: [] }}\ntotal += p.name.len",
    "some": "let o = Some(move s)\nif o is Some(t) {{ total += t.len }}",
    "block": "let t = {{\nlet u = move s\nmove u\n}}\ntotal += t.len",
    "assign": "last = move s",
    "assign_if": "if n % 2 == 1 {{ last = move s }}",
    "cond": "if eat(move s) > 13 {{ total += 3 }}",
    "cond_and": "if n % 2 == 0 && eat(move s) > 13 {{ total += 3 }}",
    "cond_or": "if n % 2 == 0 || eat(move s) > 13 {{ total += 3 }}",
    "once": "let f = || eat(move s)\ntotal += f()",
    "late": "total += late(move s, try trouble(n) else {{ return total }})",
    "array": "let a = [move s, text(n)]\ntotal += a[0].len + a[1].len",
    "leaves_call": "total += asks(move s, n) catch {{ _ => 9 }}",
    "leaves_struct": "total += builds(move s, n) catch {{ _ => 9 }}",
    "leaves_list": "total += lists(move s, n) catch {{ _ => 9 }}",
    "leaves_push": "total += pushes(move s, n) catch {{ _ => 9 }}",
    "leaves_turn": "for k in n..n + 3 {{\ntotal += late(text(k), if k % 3 == 2 {{ continue }} else {{ k }})\n}}",
    "match_moved": "match Some(move s) {{\nSome(t) => total += eat(move t)\nNone => {{}}\n}}",
}

CONDITIONS = {
    "and_eat": "maybe(n) is Some(s) && eat(move s) > 12",
    "and_read_eat": "maybe(n) is Some(s) && s.len > 12 && eat(move s) > 13",
    "guard_eat": "n % 2 == 0 && maybe(n) is Some(s) && eat(move s) > 12",
    "two": "maybe(n) is Some(s) && maybe(n + 1) is Some(t) && eat(move s) > 12 && t.len > 3",
    "both": "maybe(n) is Some(s) && maybe(n + 1) is Some(t) && eat(move t) + eat(move s) > 24",
    "passed_on": "maybe(n) is Some(s) && Some(pass(move s)) is Some(t) && t.len > 12",
    "either": "maybe(n) is Some(s) && (n % 2 == 0 || eat(move s) > 12)",
    "read_then": "maybe(n) is Some(s) && s.len > 13",
    "whole": "maybe(n) is Some(s)",
}

CONDITIONS |= {
    "leaves": "maybe(n) is Some(s) && late(text(1), try trouble(n) else {{ return total + s.len }}) > 12",
    "leaves_moved": "maybe(n) is Some(s) && late(move s, try trouble(n) else {{ return total }}) > 12",
    "not": "!(maybe(n) is Some(s) && s.len > 13)",
    "not_eat": "!(maybe(n) is Some(s) && eat(move s) > 13)",
    "or_read": "n % 4 == 1 || maybe(n) is Some(s) && s.len > 13",
    "or_eat": "maybe(n) is Some(s) && eat(move s) > 13 || maybe(n + 1) is Some(t) && t.len > 3",
    "nested": "maybe(n) is Some(s) && (maybe(n + 1) is Some(t) && t.len > s.len || n % 2 == 0) && s.len > 3",
}

PLACES = {
    "told": "let ok = {cond}\ntotal += if ok {{ 3 }} else {{ 4 }}",
    "asked": "total += if yes({cond}) {{ 3 }} else {{ 4 }}",

    "if": "if {cond} {{ total += 5 }}",
    "if_else": "if {cond} {{ total += 5 }} else {{ total += text(n).len }}",
    "while": "while {cond} {{\ntotal += 5\nif total > 20 {{ break }}\n}}",
    "in_loop": "for n in n..n + 4 {{\nif {cond} {{ continue }}\ntotal += 7\n}}",
    "value": "let v = if {cond} {{ 5 }} else {{ 6 }}\ntotal += v",
    "returns": "if {cond} {{ return total }}\ntotal += text(n).len",
    "else_if": "if n % 3 == 0 {{ total += 1 }} else if {cond} {{ total += 5 }}",
}


def body(lines):
    depth, out = 1, []
    for line in lines.split("\n"):
        line = line.strip()
        depth -= line.startswith("}")
        out.append("    " * depth + line)
        depth += line.count("{") - line.count("}") + line.startswith("}")
    return "\n".join(out)


def cases():
    for (b, binder), (u, use) in itertools.product(BINDERS.items(), USES.items()):
        if b == "again" and u not in ("eat", "push", "assign", "pass", "pass_eat", "make", "some", "cond", "read", "none", "block"):
            continue
        yield f"{b}_{u}", binder.format(use=use.format()), use.format() if b == "param" else None
    for (p, place), (c, cond) in itertools.product(PLACES.items(), CONDITIONS.items()):
        yield f"{p}_{c}", place.format(cond=cond.format()), None


def program(name, lines, inner):
    lines = lines.replace("inner(", f"inner_{name}(")
    out = ""
    if inner is not None:
        out += f"fn inner_{name}(move s: String, n: usize) -> usize\n    needs Alloc\n{{\n    var total = 0usize\n    var kept: Vec<String> = []\n    var last = text(0)\n{body(inner)}\n    total + kept.len + last.len\n}}\n\n"
    out += f"fn {name}(n: usize, mut kept: Vec<String>, mut last: String) -> usize\n    needs Alloc\n{{\n    var total = 0usize\n{body(lines)}\n    total\n}}\n\n"
    out += f"test \"{name}\" {{ told_{name}() }}\n\nfn told_{name}()\n    needs Out\n{{\n    provide Alloc = Heap {{}}\n    var told: Vec<String> = []\n    for n in 0..8 {{\n        var kept: Vec<String> = []\n        var last = \"last\".to_string()\n        let total = {name}(n, mut kept, mut last)\n        let (a, b) = (\"aaaaaaaaaaaa\".to_string(), \"bbbbbbbbbbbb\".to_string())\n        assert a == \"aaaaaaaaaaaa\" && b == \"bbbbbbbbbbbb\"\n        told.push(\"{{total}} {{last}} {{kept:?}}\")\n    }}\n    Out.println(\"{name} {{told:?}}\")\n}}\n\n"
    return out


def run(path, *args, **env):
    r = subprocess.run([DREAM, *args, "--no-cache", str(path)], capture_output=True, text=True, timeout=300, env={**os.environ, **env})
    return r.returncode, r.stdout + r.stderr


def main():
    keep = Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp())
    group = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    all_cases, failed, refused = list(cases()), 0, 0
    for at in range(0, len(all_cases), group):
        path = keep / f"named_{at}.dream"
        some = []
        for name, lines, inner in all_cases[at:at + group]:
            text = program(name, lines, inner)
            path.write_text(HEAD + text)
            code, out = run(path, "check")
            if code:
                refused += 1
                print("refused", name, next((x for x in out.split("\n") if "error" in x), ""))
            else:
                some.append((name, text))
        names = [name for name, text in some]
        path.write_text(HEAD + "".join(text for name, text in some) + "fn main()\n    needs Out\n{\n" + "".join(f"    told_{x}()\n" for x in names) + "}\n")
        code, out = run(path, "test")
        if code:
            failed += 1
            print(f"failed: test {path}\n" + "\n".join(x for x in out.split("\n") if x and " [" not in x)[:3000])
        told = {}
        for mode, args, env in [("debug", ["run"], {}), ("release", ["run", "--release"], {}), ("spoiled", ["run", "--release"], {"DREAM_RETURNS": "everywhere"}), ("spoiled debug", ["run"], {"DREAM_RETURNS": "everywhere"}), ("interpreter", ["run", "--interp"], {})]:
            code, out = run(path, *args, **env)
            told[mode] = out
            if code or out != told["debug"] or len(out.splitlines()) < len(names):
                failed += 1
                print(f"failed: {mode} {path}\n" + "\n".join(x for x, y in zip(out.split("\n"), told["debug"].split("\n")) if x != y or "assert" in x)[:2000])
    print(f"{len(all_cases)} cases: {refused} refused, {failed} failed")
    sys.exit(failed != 0)


main()
