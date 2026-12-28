import collections
import concurrent.futures
import itertools
import os
import random
import re
import sys

import lent_by_methods as table

LONG = "the text of the asked one which is long"
HOSTS = ("a trait", "a trait of a type", "a service", "an object", "a generic trait")
KINDS = ("fn", "move fn", "once fn")
PIECES = ("view", "text", "maybe a view")
LENT = ("it ends with the call", "it ends with a Heap", "it lives on")
KEEPERS = ("in a variable", "past an inner Heap", "in a cell")
ROUTES = (
    "called",
    "to a function",
    "by another name",
    "in a field",
    "in an option",
    "in a list",
    "returned",
    "in a task",
    "to a function that is a value",
    "to a method that is a value",
    "by two generic functions",
    "to a service",
    "to an object",
    "to a type parameter",
    "in a closure",
    "in a closure that is a value",
    "by a tuple",
)


def cases():
    for case in itertools.product(HOSTS, KINDS, PIECES, LENT, KEEPERS, ROUTES):
        host, kind, piece, lent, keeper, route = case
        if keeper == "in a cell" and piece != "view" or keeper == "in a variable" and kind == "move fn":
            continue
        if route.endswith("that is a value") and "closure" not in route and piece == "text":
            continue
        if kind != "move fn" and route in ("in a field", "in an option", "in a list", "returned", "by a tuple"):
            continue
        yield case


def program(k, case):
    host, kind, piece, lent, keeper, route = case
    real = {"view": "str", "text": "String", "maybe a view": "Option<str>"}[piece]
    given = f"move {real}" if piece == "text" else real
    named = lambda p: f"{kind}({'move ' if piece == 'text' else ''}{p}) -> bool"
    typed, takes = named(real), "move say" if kind == "move fn" else "say"
    m = "move " if kind == "move fn" else ""
    made = {"view": "X", "text": "X.to_string()", "maybe a view": "Some(X)"}[piece]
    before, x = {
        "it ends with the call": ('let own: String = "{a}"; ', "own"),
        "it ends with a Heap": ('provide Alloc = Heap {}; let own: str = "{a}"; ', "own"),
        "it lives on": ("", "a"),
    }[lent]
    lends = lambda say: f"{before}_ = {say}({made.replace('X', x)})"
    if route in ("to a function that is a value", "to a method that is a value") and lent == "it ends with the call":
        before = f"provide Alloc = Heap {{}}; {before}"
    ask = f"fn ask(a: str, {m}say: {typed}) needs Alloc {{ {lends('say')} }}\n"
    more, needs, handler, a = "", "", "", "self.a"
    body = {
        "called": lends("say").replace("{a}", "{self.a}").replace("(a)", "(self.a)").replace("(a.", "(self.a."),
        "to a function": f"ask({a}, {takes})",
        "by another name": f"let named = {takes}; ask({a}, {'move named' if m else 'named'})",
        "in a field": f"by_field({a}, Held {{ say: {takes} }})",
        "in an option": f"by_option({a}, Some({takes}))",
        "in a list": f"var all: Vec<{typed}> = []; all.push({takes}); by_list({a}, all)",
        "returned": f"let named = same({takes}); ask({a}, move named)",
        "in a task": f"let task = Io.spawn(|| {{ ask({a}, {takes}); 1 }}); _ = Io.wait(move task)",
        "to a function that is a value": f"let f: static fn(str, {'move ' if m else ''}{typed}) = ask; f({a}, {takes})",
        "to a method that is a value": f"let f: static fn(One, str, {'move ' if m else ''}{typed}) = One.tell; f(One {{ n: 1 }}, {a}, {takes})",
        "by two generic functions": f"first<{real}>({a}, |a, {'say' if not m else 'say'}| 1, {takes})",
        "to a service": f"Tells.tell({a}, {takes})",
        "to an object": f"let o: any Told = One {{ n: 1 }}; o.tell({a}, {takes})",
        "to a type parameter": f"by_type(One {{ n: 1 }}, {a}, {takes})",
        "in a closure": f"ask({a}, {m}|{'move ' if piece == 'text' else ''}p| say({'move ' if piece == 'text' else ''}p))",
        "in a closure that is a value": f"let g = {m}|{'move ' if piece == 'text' else ''}p: {real}| say({'move ' if piece == 'text' else ''}p); ask({a}, {'move g' if m else 'g'})",
        "by a tuple": f"by_tuple({a}, (1, {takes}))",
    }[route]
    if route == "by two generic functions":
        body = f"let own: String = \"{{self.a}}\"; first<{real}>({made.replace('X', 'own' if lent != 'it lives on' else 'self.a')}, {takes})"
        if lent == "it ends with a Heap":
            body = "provide Alloc = Heap {}; " + body.replace("let own: String", "let own: str")
        g = lambda t: f"({'move ' if piece == 'text' else ''}x: T, {m}say: {named('T')})"
        px = "move x" if piece == "text" else "x"
        more = f"fn second<T>{g(0)} {{ _ = say({px}) }}\nfn first<T>{g(0)} {{ second<T>({px}, {takes}) }}\n"
    more += {
        "in a field": f"struct Held {{ say: {typed} }}\nfn by_field(a: str, h: Held) needs Alloc {{ {lends('(h.say)')} }}\n",
        "in an option": f"fn by_option(a: str, h: Option<{typed}>) needs Alloc {{ if h is Some(say) {{ {lends('say')} }} }}\n",
        "in a list": f"fn by_list(a: str, h: [{typed}]) needs Alloc {{ for say in h {{ {lends('say')} }} }}\n",
        "returned": f"fn same(move say: {typed}) -> {typed} {{ say }}\n",
        "by a tuple": f"fn by_tuple(a: str, h: (i64, {typed})) needs Alloc {{ {lends('(h.1)')} }}\n",
    }.get(route, "")
    one = f"struct One {{ n: usize }}\nimpl One {{ fn tell(self, a: str, {m}say: {typed}) needs Alloc {{ {lends('say')} }} }}\n"
    told = f"trait Told {{ fn tell(self, a: str, {m}say: {typed}) needs Alloc }}\n" + one.replace("impl One", "impl Told for One")
    if route == "to a method that is a value":
        more += one
    if route in ("to an object", "to a type parameter"):
        more += told
    if route == "to a type parameter":
        more += f"fn by_type<O: Told>(o: O, a: str, {m}say: {typed}) needs Alloc {{ o.tell(a, {takes}) }}\n"
    if route == "to a service":
        more += f"service Tells {{ fn tell(a: str, {m}say: {typed}) needs Alloc }}\nstruct One {{ n: usize }}\nimpl Tells for One {{ fn tell(self, a: str, {m}say: {typed}) needs Alloc {{ {lends('say')} }} }}\n"
        needs, handler = ", Tells", "provide Tells = One { n: 1 }; "
    if route == "in a task":
        needs = ", Io"
    if "ask(" in body or "= ask" in body:
        more += ask
    if route in ("to a function that is a value", "to a method that is a value"):
        more = more.replace(" needs Alloc {", " {")
    text = more + ("struct Cell { text: P }\n".replace("P", real) if keeper == "in a cell" else "") + "struct Q { a: str }\n"
    sign = lambda p: f"fn run(self, {m}say: {named(p)}) needs Alloc{needs}"
    generic, who, piece_of, asked = "", "Q", real, "q.run("
    if host in ("a trait", "an object", "a generic trait"):
        text += f"trait S {{ type Piece; {sign('Self.Piece')} }}\nimpl S for Q {{ type Piece = {real}; {sign(real)} {{ {body} }} }}\n"
        who = f"any S<Piece = {real}>" if host == "an object" else who
        if host == "a generic trait":
            generic, who = f"<T: S<Piece = {real}>>", "T"
    elif host == "a trait of a type":
        text += f"trait S<M> {{ {sign('M')} }}\nimpl S<{real}> for Q {{ {sign(real)} {{ {body} }} }}\n"
    else:
        text += f"service S<M> {{ {sign('M').replace('self, ', '')} }}\nimpl S<{real}> for Q {{ {sign(real)} {{ {body} }} }}\n"
        asked = f"S<{real}>.run("
    param = "move p" if piece == "text" else "p"
    heap = "provide Alloc = Heap {}; " if keeper == "past an inner Heap" else ""
    provides = ""
    if host == "a service":
        needs += f", S<{real}>"
        handler = f"provide S = Q {{ a: \"{LONG}\" }}; {handler}"
    read = {"view": "kept", "text": "kept", "maybe a view": '(kept else { "" })'}[piece]
    empty = {"view": '""', "text": '""', "maybe a view": "None"}[piece]
    if keeper == "in a cell":
        call = f"let cell = Ref.new(Cell {{ text: \"\" }}); {{ {provides}{asked}{m}|{param}| {{ cell.text = {param}; true }}) }}"
        read = "cell.text"
    elif kind == "move fn":
        call = f"{{ {heap}let cell = Ref.new(Seen {{ all: [] }}); {provides}{asked}move |{param}| {{ cell.all.push({param}); true }}); kept = cell.all[0]{'.clone()' if piece == 'text' else ''} }}"
        text += f"struct Seen {{ all: Vec<{real}> }}\n"
        call = f"var kept: {real} = {empty}; {call}"
    else:
        call = f"var kept: {real} = {empty}; {{ {heap}{provides}{asked}|{param}| {{ kept = {param}; true }}) }}"
    after = f"let other: [String] = [\"{'x' * len(LONG)}\", \"{'y' * len(LONG)}\"]; expect other.len == 2; let seen: str = {read}; expect seen == \"{LONG}\""
    text += f"fn keeps{generic}(q: {who}) needs Alloc{needs} {{ {call}; {after} }}\n"
    text += f"fn all() needs Alloc{', Io' if route == 'in a task' else ''} {{ {handler}keeps(Q {{ a: \"{LONG}\" }}) }}\n"
    names = "ask S Q Cell Seen Held One Told Tells by_field by_option by_list by_tuple by_type same first second keeps all".split()
    for name in names:
        text = re.sub(rf"(?<![\w.]){name}(?!\w)(?!:)" if name in ("all", "same") else rf"(?<![\w.]){name}(?!\w)", f"{name}{k}", text)
    return text.replace(f"all{k}.push", "all.push").replace(f"var all{k}", "var all").replace(f"a, all{k})", "a, all)"), f"all{k}"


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
    print(f"{len(here)} programs: {len(refused)} refused, {len(wrong)} WRONG, {len(faults) - len(wrong)} leaks")
    for i in range(6 * bool(wrong)):
        print("WRONG", collections.Counter(f[1][i] for f in wrong if f[1]).most_common(17))
    for f in wrong[:int(os.environ.get("SHOW") or 3)]:
        print("   ", *f)
    if os.environ.get("WHY"):
        for route in ROUTES:
            those = [(k, c) for k, c in here if c[5] == route]
            right = [(k, c) for k, c in those if c[3] == "it lives on" and c[4] != "past an inner Heap"]
            print(f"{route}: {len(those)}, refused {sum(k in refused for k, _ in those)}; right {len(right)}, of them refused {sum(k in refused for k, _ in right)}")
            for w, n in collections.Counter(re.sub(r"`[^`]*`", "..", refused[k])[:130] for k, c in right if k in refused).most_common(4):
                print("     ", n, w)
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
