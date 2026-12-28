import collections
import concurrent.futures
import itertools
import os
import random
import re
import sys

import lent_by_methods as table

LONG = "the text of the asked one which is long"
HOSTS = ("a trait", "a service", "a generic trait")
KINDS = ("fn", "once fn", "move fn")
KEEPERS = ("in a variable", "past an inner Heap")
CHAINS = ("at once", "by a second helper", "by a method", "by a trait", "by a service", "by an object")

OWN = 'let own: String = "{self.a}"; '
HELPERS = {
    "its argument": ("a: str", "SAY(a)", "self.a", "", True),
    "a part of it": ("a: str", "SAY(a[0..])", "self.a", "", True),
    "a text of its own": ("a: str", 'let own: String = "{a}"; SAY(own)', "self.a", "", False),
    "a text out of Alloc": ("a: str", 'let own: str = "{a}"; SAY(own)', "self.a", "", False),
    "a text of an inner Heap": ("a: str", 'provide Alloc = Heap {}; let own: str = "{a}"; SAY(own)', "self.a", "", False),
    "an argument that ends": ("a: str", "SAY(a)", "own", OWN, False),
    "an argument made for it": ("a: String", "SAY(a)", "self.a.to_string()", "", False),
    "a field": ("a: String", "SAY(a)", "self.l[0]", "", True),
    "what it takes": ("move a: String", "SAY(a)", "self.a.to_string()", "", False),
    "an element": ("l: Vec<String>", "SAY(l[0])", "self.l", "", True),
    "an element of a part": ("l: [String]", "SAY(l[0])", "self.l", "", True),
    "each element": ("l: [String]", "for x in l { SAY(x) }", "self.l", "", True),
    "an element of a list that ends": ("l: [String]", "SAY(l[0])", "[self.a.to_string()]", "", False),
    "an element it takes away": ("mut l: Vec<String>", 'SAY(l[0]); l.clear(); l.push("another text of the same length, yes")', "mut l", "var l: Vec<String> = [self.a.to_string()]; ", False),
    "the first of two": ("a: str, b: str", "SAY(a); _ = b.len", "self.a, own", OWN, True),
    "the second of two": ("a: str, b: str", "SAY(b); _ = a.len", "self.a, own", OWN, False),
    "one of two": ("a: str, b: str", "SAY(if a.len == 0 { a } else { b })", "self.a, own", OWN, False),
    "what a list views": ("l: [str]", "SAY(l[0])", "[self.a]", "", True),
    "what a list views that ends": ("l: [str]", "SAY(l[0])", "[own]", OWN, False),
    "a field of a value": ("h: Held", "SAY(h.t)", "Held { t: self.a.to_string() }", "", False),
    "a field of its field": ("h: Held", "SAY(h.t)", "self.o[0]", "", True),
    "a view in a value": ("h: Seen", "SAY(h.t)", "Seen { t: self.a }", "", True),
    "a view in a value that ends": ("h: Seen", "SAY(h.t)", "Seen { t: own }", OWN, False),
    "an array": ("l: [String; 1]", "SAY(l[0])", "[self.a.to_string()]", "", False),
    "an array of the asked one": ("l: [String; 1]", "SAY(l[0])", "self.r[0]", "", True),
    "a variable": ("a: str", 'var t: str = ""; t = a; SAY(t)', "self.a", "", True),
    "a variable with its own": ("a: str", 'let own: String = "{a}"; var t: str = a; t = own; SAY(t)', "self.a", "", False),
    "its own, later": ("a: str, n: i64", 'let own: String = "{a}"; var t: str = a; for i in 0..n { if i == 1 { SAY(t) }; t = own }', "self.a, 2", "", False),
    "what a cell holds": ("c: Ref<Cell>", "SAY(c.text)", "c", "let c = Ref.new(Cell { text: self.a }); ", None),
    "what a cell holds that ends": ("c: Ref<Cell>", "SAY(c.text)", "c", OWN + "let c = Ref.new(Cell { text: own }); ", False),
    "what it puts in a cell": ("c: Ref<Cell>, a: str", 'let own: String = "{a}"; c.text = own; SAY(c.text); c.text = ""', "c, self.a", 'let c = Ref.new(Cell { text: "" }); ', False),
    "what a closure makes": ("make: fn() -> str", "SAY(make())", '|| { let t: str = "{self.a}"; t }', "", False),
    "what a closure gives": ("make: fn() -> str", "SAY(make())", "|| self.a", "", None),
    "what a method gives": ("t: Held", "SAY(t.text())", "self.o[0]", "", True),
    "what a method gives of what ends": ("t: Held", "SAY(t.text())", "Held { t: self.a.to_string() }", "", False),
    "what a bound gives": ("t: Held", "by_bound(t, SAY1)", "self.o[0]", "", True),
    "what a bound makes": ("t: Held", "by_making(t, SAY1)", "self.o[0]", "", False),
    "what an object gives": ("t: any Text", "SAY(t.text())", "Held { t: self.a.to_string() }", "", False),
    "by a closure": ("a: str", "let f = || { _ = SAY(a) }; f()", "self.a", "", True),
    "its own by a closure": ("a: str", 'let own: String = "{a}"; let f = || { _ = SAY(own) }; f()', "self.a", "", False),
    "what a closure is given": ("a: str", 'with_text(|x| { _ = SAY(x) }); _ = a.len', "self.a", "", False),
    "under another name": ("a: str", 'let own: String = "{a}"; let named = SAY1; named(own)', "self.a", "", False),
    "what it yields": ("a: str", "for x in each_text(a) { SAY(x) }", "self.a", "", False),
    "itself again": ("a: str, n: i64", "if n == 0 { SAY(a) } else { SELF(a, n - 1, SAY1) }", "self.a, 2", "", True),
    "itself again with its own": ("a: str, n: i64", 'if n == 0 { SAY(a) } else { let own: String = "{a}"; SELF(own, n - 1, SAY1) }', "self.a, 2", "", False),
    "itself again, turned round": ("a: str, b: str, n: i64", "if n == 0 { SAY(a) } else { SELF(b, a, n - 1, SAY1) }", "self.a, own, 1", OWN, False),
    "one after the other": ("a: str, n: i64", "if n == 0 { SAY(a) } else { other_way(a, n, SAY1) }", "self.a, 2", "", True),
    "one after the other with its own": ("a: str, n: i64", "if n == 0 { SAY(a) } else { other_own(a, n, SAY1) }", "self.a, 2", "", False),
    "after it failed": ("a: str", "if a.len == 0 { return }; SAY(a)", "self.a", "", True),
    "a text that is written down": ("a: str", f'SAY("{LONG}"); _ = a.len', "self.a", "", True),
    "what it gives back": ("a: str", "SAY(pick(a, a))", "self.a", "", True),
    "what it picks of its own": ("a: str", 'let own: String = "{a}"; SAY(pick(a, own))', "self.a", "", False),
    "what a generic one lends": ("a: str", "by_type<str>(a, SAY1)", "self.a", "", True),
    "its own by a generic one": ("a: str", 'let own: String = "{a}"; by_type<str>(own, SAY1)', "self.a", "", False),
    "by a match": ("a: Option<String>", 'if a is Some(x) { SAY(x) }', "self.m[0]", "", True),
    "by a match of what ends": ("a: Option<String>", 'if a is Some(x) { SAY(x) }', "Some(self.a.to_string())", "", False),
}


def cases():
    for case in itertools.product(HELPERS, CHAINS, HOSTS, KINDS, KEEPERS):
        what, chain, host, kind, keeper = case
        if kind != "fn" and (chain not in ("at once", "by a second helper") or what in ("each element", "its own, later", "by a closure", "its own by a closure", "what a closure is given", "what it yields")):
            continue
        if keeper == "past an inner Heap" and host != "a trait":
            continue
        yield case


def is_right(case):
    what, chain, host, kind, keeper = case
    right = HELPERS[what][4]
    return None if right and (kind == "move fn" and host == "a service" or keeper != "in a variable") else right


def program(k, case):
    what, chain, host, kind, keeper = case
    params, body, args, before, _ = HELPERS[what]
    m = "move " if kind == "move fn" else ""
    say = f"{m}say: {kind}(str)"
    names = [q.split(":")[0].strip() for q in params.split(", ")]
    passed = ", ".join(q if q.startswith("mut ") else f"move {q[5:]}" if q.startswith("move ") else q for q in names)
    body = body.replace("SAY1", f"{m}say").replace("SAY", "say").replace("SELF(", "lends(")
    text = f"fn lends({params}, {say}) needs Alloc {{ {body} }}\n"
    needs, handler = "", ""
    tells = lambda own: f"fn tells({own}{params}, {say}) needs Alloc"
    does = f"{{ lends({passed}, {m}say) }}"
    call = {
        "at once": "lends(",
        "by a second helper": "tells(",
        "by a method": "one.tells(",
        "by a trait": "by_trait(one, ",
        "by a service": "Tells.tells(",
        "by an object": "o.tells(",
    }[chain]
    if chain == "by a second helper":
        text += f"{tells('')} {does}\n"
    elif chain != "at once":
        text += "struct One { n: usize }\n"
        before += "let one = One { n: 1 }; "
    if chain == "by a method":
        text += f"impl One {{ {tells('self, ')} {does} }}\n"
    elif chain in ("by a trait", "by an object"):
        text += f"trait Told {{ {tells('self, ')} }}\nimpl Told for One {{ {tells('self, ')} {does} }}\n"
        text += f"fn by_trait<O: Told>(o: O, {params}, {say}) needs Alloc {{ o.tells({passed}, {m}say) }}\n"
        if chain == "by an object":
            before += "let o: any Told = one; "
    elif chain == "by a service":
        text += f"service Tells {{ {tells('')} }}\nimpl Tells for One {{ {tells('self, ')} {does} }}\n"
        before = before.replace("let one = One { n: 1 }; ", "")
        needs, handler = ", Tells", "provide Tells = One { n: 1 }; "
    more = {
        "by_bound": f"fn by_bound<T: Text>(t: T, {say}) {{ say(t.text()) }}\n",
        "by_making": f"fn by_making<T: Text>(t: T, {say}) needs Alloc {{ say(t.made()) }}\n",
        "with_text": 'fn with_text(f: fn(str)) needs Alloc { let own: String = "' + LONG + '".to_string(); f(own) }\n',
        "each_text": 'fn each_text(a: str) -> Iter<String> needs Alloc { yield a.to_string() }\n',
        "other_way": f"fn other_way(a: str, n: i64, {say}) needs Alloc {{ lends(a, n - 1, {m}say) }}\n",
        "other_own": f"fn other_own(a: str, n: i64, {say}) needs Alloc {{ let own: String = \"{{a}}\"; lends(own, n - 1, {m}say) }}\n",
        "pick": "fn pick(a: str, b: str) -> str { if a.len == 0 { a } else { b } }\n",
        "by_type": f"fn by_type<T>(x: T, {m}say: {kind}(T)) {{ say(x) }}\n",
    }
    text += "".join(v for w, v in more.items() if f"{w}(" in body or f"{w}<" in body)
    text += "trait Text { fn text(self) -> str\n fn made(self) -> str needs Alloc }\nstruct Held { t: String }\nimpl Text for Held { fn text(self) -> str { self.t }\n fn made(self) -> str needs Alloc { \"{self.t}\" } }\n"
    text += "struct Seen { t: str }\nstruct Cell { text: str }\nstruct Q { a: str, l: [String], r: [[String; 1]], o: [Held], m: [Option<String>] }\n"
    run = f"{{ {before}{call}{args}, {m}say) }}"
    sign = lambda p: f"fn run(self, {m}say: {kind}({p})) needs Alloc{needs}"
    one = f'"{LONG}".to_string()'
    lists = f"let l: Vec<String> = [{one}]; let r: Vec<[String; 1]> = [[{one}]]; let h: Vec<Held> = [Held {{ t: {one} }}]; let m: Vec<Option<String>> = [Some({one})]; "
    made = f"Q {{ a: \"{LONG}\", l, r, o: h, m }}"
    generic, who, asked = "", "Q", "q.run("
    if host == "a service":
        text += f"service S<M> {{ {sign('M').replace('self, ', '')} }}\nimpl S<str> for Q {{ {sign('str')} {run} }}\n"
        needs, asked = needs + ", S<str>", "S<str>.run("
        handler = f"provide S = {made}; " + handler
    else:
        text += f"trait S {{ type Piece; {sign('Self.Piece')} }}\nimpl S for Q {{ type Piece = str; {sign('str')} {run} }}\n"
        if host == "a generic trait":
            generic, who = "<T: S<Piece = str>>", "T"
    heap = "provide Alloc = Heap {}; " if keeper == "past an inner Heap" else ""
    if kind == "move fn":
        call = f"var kept: str = \"\"; let cell = Ref.new(Cell {{ text: \"\" }}); {{ {heap}{asked}move |p| {{ cell.text = p }}) }}; kept = cell.text"
    else:
        call = f"var kept: str = \"\"; {{ {heap}{asked}|p| {{ kept = p }}) }}"
    after = f"let other: [String] = [\"{'x' * len(LONG)}\", \"{'y' * len(LONG)}\"]; expect other.len == 2; expect kept == \"{LONG}\""
    text += f"fn keeps{generic}(q: {who}) needs Alloc{needs} {{ {call}; {after} }}\n"
    text += f"fn everything() needs Alloc {{ {lists}{handler}keeps({made}) }}\n"
    for name in "lends tells One Told Tells by_trait by_bound by_making with_text each_text other_way other_own pick by_type Text Held Seen Q S Cell keeps everything".split():
        text = re.sub(rf"(?<![\w.]){name}(?!\w)", f"{name}{k}", text)
    return text.replace(f"fn tells{k}(self", "fn tells(self").replace(f"service Tells{k} {{ fn tells{k}(", f"service Tells{k} {{ fn tells("), f"everything{k}"


def main():
    every = list(enumerate(cases()))
    random.Random(0).shuffle(every)
    if len(sys.argv) > 2 and sys.argv[1] == "show":
        k, case = next(x for x in every if x[0] == int(sys.argv[2]))
        print(case)
        print(program(k, case)[0])
        return
    table.program, table.HEAD = program, "use std.alloc.Heap\nuse std.refs.Ref\n"
    part, of = (int(x) for x in (os.environ.get("PART") or "0/1").split("/"))
    here = every[part::of]
    table.KEEP.mkdir(parents=True, exist_ok=True)
    refused, faults = {}, []
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        for r, f in pool.map(table.judge, [(f"{part}-{i}", here[i:i + table.SIZE]) for i in range(0, len(here), table.SIZE)]):
            refused.update(r)
            faults += f
    wrong = [f for f in faults if f[0] == "WRONG"]
    right = [(k, c) for k, c in here if is_right(c)]
    lost = [(k, c, refused[k]) for k, c in right if k in refused]
    print(f"{len(here)} programs: {len(refused)} refused, {len(wrong)} WRONG, {len(faults) - len(wrong)} leaks; {len(right)} right ones, {len(lost)} of them REFUSED")
    for f in wrong[:int(os.environ.get("SHOW") or 3)]:
        print("   ", *f)
    for (what, chain), n in collections.Counter((c[0], c[1]) for _, c, _ in lost).most_common(40):
        k, _, why = next(x for x in lost if x[1][:2] == (what, chain))
        print("REFUSED", n, what, "/", chain, k, why[:160])
    if os.environ.get("WHY"):
        for (what, why), n in sorted(collections.Counter((c[0], re.sub(r"`[^`]*`", "..", refused[k])[:110]) for k, c in here if k in refused and not is_right(c)).items()):
            print(n, what, "/", why)
        print("accepted and not said to be right:", collections.Counter(c[0] for k, c in here if k not in refused and not is_right(c)))
    sys.exit(bool(wrong or lost))


if __name__ == "__main__":
    main()
