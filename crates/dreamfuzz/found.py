import random

import filled

HEAD = """use std.alloc.{Arena, Heap}
use std.refs.Ref

struct Node { n: usize, tag: Ref<usize>, next: Ref<Node>? = None }
struct Both { x: Ref<Node>, y: Ref<Node> }
struct Work { all: Vec<Ref<Node>>, best: Ref<Node> }

impl Work {
    fn add(mut self, x: Ref<Node>) needs Alloc { self.all.push(x); if x.n > self.best.n { self.best = x } }
    fn top(self) -> Ref<Node> { self.best }
}

fn node(n: usize) -> Ref<Node> needs Alloc { Ref.new(Node { n, tag: Ref.new(n * 10) }) }
fn seen(x: Ref<Node>) -> usize { x.n + x.tag.get() + if x.next is Some(y) { y.n * 7 + y.tag.get() } else { 0 } }
fn junk() -> usize { provide Alloc = Arena.new(1000); let a = "zzzzzzzzzzzzzzzzzzzzzzzzzz{7usize}"; let b = [99usize, 98, 97, 96].to_vec(); let c = "yyyyyyyyyyyyyyyyyyyyyyyy{a.len}"; a.len + b.len + c.len }
fn same(x: Ref<Node>) -> Ref<Node> { x }
fn more(x: Ref<Node>, y: Ref<Node>) -> Ref<Node> { if x.n >= y.n { x } else { y } }
fn at<T>(mut v: Vec<T>, i: usize) -> mut T { v[i] }
fn first<T: Copy>(v: [T]) -> T { v[0] }
fn grow(mut v: Vec<Ref<Node>>, x: Ref<Node>) needs Alloc { v.push(x) }
fn turn(mut v: Vec<Ref<Node>>) { if v.len > 1 { let a = v[0]; v[0] = v[v.len - 1]; v[v.len - 1] = a } }
fn twin(x: Ref<Node>) -> Ref<Node> needs Alloc { Ref.new(Node { ..x.get() }) }
fn join(v: [Ref<Node>]) { if v.len > 1 { v[0].next = Some(v[1]) } }
fn copied(v: [Ref<Node>]) -> Vec<Ref<Node>> needs Alloc { v.to_vec() }
fn with(mut v: Vec<Ref<Node>>, f: fn(mut Vec<Ref<Node>>)) { f(mut v) }
"""


class Node:
    def __init__(self, n, home, tag=None):
        self.n, self.home, self.next = n, home, None
        self.tag = tag or Tag(n * 10, home)


class Tag:
    def __init__(self, n, home):
        self.n, self.home = n, home


class Home:
    def __init__(self):
        self.ended = False


class Found:
    def __init__(self, r, k):
        self.r, self.k, self.kind, self.count = r, k, "found", 0
        self.wrong, self.shapes, self.after = False, [], []

    def use(self, x):
        if x.home.ended:
            self.wrong = True
        return x

    def seen(self, x):
        r = self.use(x).n + self.use(x.tag).n
        if x.next:
            r += self.use(x.next).n * 7 + self.use(x.next.tag).n
        return r

    def name(self):
        self.count += 1
        return f"v{self.count}"

    def pick(self, kind):
        found = [(n, v) for scope in self.scopes for n, (k, v) in scope.items() if k == kind]
        return self.r.choice(found) if found else None

    def filled(self, least=1):
        found = [(n, v) for scope in self.scopes for n, (k, v) in scope.items() if k == "list" and len(v) >= least]
        return self.r.choice(found) if found else None

    def ref(self, depth=0):
        r, ways = self.r, []
        text, x = self.pick("ref")
        ways += [("name", 5)]
        lists = self.filled()
        if lists:
            ways += [("index", 2), ("last", 1), ("place", 1), ("first", 1), ("most", 1), ("search", 1)]
        if depth < 2:
            ways += [("same", 1), ("more", 1), ("if", 1), ("tuple", 1), ("both", 1), ("closure", 1), ("option", 1)]
        if self.can:
            ways += [("node", 2), ("twin", 1)]
        table, work = self.pick("table"), self.pick("work")
        if table and table[1]:
            ways += [("get", 3)]
        if work:
            ways += [("top", 2)]
        if x.next:
            ways += [("next", 2)]
        how = r.choices([w for w, _ in ways], [n for _, n in ways])[0]
        if how == "name":
            return text, x
        self.shapes.append(how)
        if how == "node":
            n = r.randint(3, 40)
            return f"node({n})", Node(n, self.home)
        if how == "twin":
            self.use(x)
            y = Node(x.n, self.home, x.tag)
            y.next = x.next
            return f"twin({text})", y
        if how == "next":
            self.use(x)
            return f"(if {text}.next is Some(z) {{ z }} else {{ {text} }})", x.next
        if how in ("index", "last", "place", "first", "most", "search"):
            v, items = lists
            i = r.randrange(len(items))
            if how == "index":
                return f"{v}[{i}]", items[i]
            if how == "last":
                return f"(if {v}.last() is Some(z) {{ z }} else {{ {text} }})", items[-1]
            if how == "place":
                return f"at(mut {v}, {i})", items[i]
            if how == "first":
                return f"first({v})", items[0]
            for y in items:
                self.use(y)
            if how == "most":
                best = items[0]
                for y in items:
                    best = y if y.n > best.n else best
                return f"{{ var b = {v}[0]; for z in {v} {{ if z.n > b.n {{ b = z }} }}; b }}", best
            n = items[i].n
            return f"{{ let kept: Vec<Ref<Node>> = {v}.iter().filter(|z| z.n == {n}).collect(); kept[0] }}" if self.can else f"{{ var b = {v}[0]; for z in {v} {{ if z.n == {n} {{ b = z; break }} }}; b }}", next(y for y in items if y.n == n)
        if how == "get":
            m, items = table
            key = r.choice(list(items))
            return f"(if {m}.get({key}) is Some(z) {{ z }} else {{ {text} }})", items[key]
        if how == "top":
            return f"{work[0]}.top()", work[1][1]
        a, x = self.ref(depth + 1)
        if how == "same":
            return f"same({a})", x
        if how == "closure":
            return f"{{ let g = || {a}; g() }}", x
        if how == "option":
            return f"{{ let o: Ref<Node>? = Some({a}); o.unwrap() }}", x
        b, y = self.ref(depth + 1)
        if how == "tuple":
            i = r.randrange(2)
            return f"({a}, {b}).{i}", (x, y)[i]
        if how == "both":
            i = r.randrange(2)
            return f"Both {{ x: {a}, y: {b} }}.{'xy'[i]}", (x, y)[i]
        self.use(x), self.use(y)
        if how == "more":
            return f"more({a}, {b})", x if x.n >= y.n else y
        c, z = self.pick("ref")
        n = r.randint(1, 20)
        self.use(z)
        return f"(if {c}.n > {n} {{ {a} }} else {{ {b} }})", x if z.n > n else y

    def lines(self, depth, count):
        r, out, pad = self.r, [], "    " * (depth + 1)
        for _ in range(count):
            ways = ["let", "var", "set", "set", "link", "tag", "whole"]
            if self.can:
                ways += ["list", "list", "table", "work", "push", "push", "push", "grow", "insert", "add", "copy", "in_closure"]
            if self.filled(2):
                ways += ["turn", "join", "each", "put_at"]
            if depth < 2:
                ways += ["block", "block", "loop"]
            how = r.choice(ways)
            here = self.scopes[-1]
            if how in ("let", "var"):
                text, x = self.ref()
                v = self.name()
                if how == "var":
                    self.free.add(v)
                here[v] = ("ref", x)
                out.append(f"{pad}{how} {v} = {text}")
            elif how == "set":
                found = [(v, s) for s in self.scopes for v in s if v in self.free]
                if found:
                    text, x = self.ref()
                    v, scope = r.choice(found)
                    scope[v] = ("ref", x)
                    out.append(f"{pad}{v} = {text}")
            elif how in ("link", "tag", "whole"):
                v, x = self.pick("ref")
                text, y = self.ref()
                self.use(x)
                if how == "link":
                    x.next = y
                    out.append(f"{pad}{v}.next = Some({text})")
                elif how == "tag":
                    self.use(y)
                    x.tag = y.tag
                    out.append(f"{pad}{{ let t = {text}; {v}.tag = t.tag }}")
                else:
                    self.use(y)
                    x.n, x.tag, x.next = y.n, y.tag, y.next
                    out.append(f"{pad}{{ let t = {text}; {v}.set(t.get()) }}")
            elif how == "list":
                v = self.name()
                items = [self.ref() for _ in range(r.randint(1, 3))]
                here[v] = ("list", [x for _, x in items])
                self.owner[v] = self.home
                out.append(f"{pad}var {v}: Vec<Ref<Node>> = [{', '.join(t for t, _ in items)}]")
            elif how == "copy" and self.filled():
                w, items = self.filled()
                v = self.name()
                here[v] = ("list", list(items))
                self.owner[v] = self.home
                out.append(f"{pad}var {v} = {r.choice([f'copied({w})', f'{w}.to_vec()', f'{w}.clone()'])}")
            elif how == "table":
                v = self.name()
                here[v] = ("table", {})
                self.owner[v] = self.home
                out.append(f"{pad}var {v}: Map<usize, Ref<Node>> = Map.new()")
            elif how == "work":
                v = self.name()
                text, x = self.ref()
                here[v] = ("work", [[], x])
                self.owner[v] = self.home
                out.append(f"{pad}var {v} = Work {{ all: [], best: {text} }}")
            elif how in ("push", "grow", "insert", "add", "in_closure"):
                kind = {"insert": "table", "add": "work"}.get(how, "list")
                found = self.pick(kind)
                if not found or self.owner[found[0]] is not self.home:
                    continue
                v, items = found
                text, x = self.ref()
                if how == "insert":
                    key = r.randrange(5)
                    items[key] = x
                    out.append(f"{pad}{v}.insert({key}, {text})")
                elif how == "add":
                    self.use(x), self.use(items[1])
                    items[0].append(x)
                    if x.n > items[1].n:
                        items[1] = x
                    out.append(f"{pad}{v}.add({text})")
                else:
                    items.append(x)
                    text = f"{{ let t = {text}; {v}.push(t) }}" if how == "push" else f"{{ let t = {text}; grow(mut {v}, t) }}" if how == "grow" else f"{{ let t = {text}; with(mut {v}, |mut all| all.push(t)) }}"
                    out.append(pad + text)
            elif how in ("turn", "join", "each", "put_at"):
                v, items = self.filled(2)
                if how == "turn":
                    items[0], items[-1] = items[-1], items[0]
                    out.append(f"{pad}turn(mut {v})")
                elif how == "join":
                    self.use(items[0]).next = items[1]
                    out.append(f"{pad}join({v})")
                elif how == "each":
                    text, y = self.ref()
                    for x in items:
                        self.use(x).next = y
                    out.append(f"{pad}{{ let t = {text}; for z in {v} {{ z.next = Some(t) }} }}")
                else:
                    text, y = self.ref()
                    i = r.randrange(len(items))
                    items[i] = y
                    out.append(f"{pad}{{ let t = {text}; {v}[{i}] = t }}")
            elif how in ("block", "loop"):
                own = how == "block" and r.random() < 0.8
                before = self.home, self.can
                if own:
                    self.home, self.can = Home(), True
                    self.homes.append(self.home)
                self.scopes.append({})
                inner = self.lines(depth + 1, r.randint(1, 4))
                if own:
                    self.home.ended = True
                    inner.insert(0, f"{pad}    provide Alloc = {r.choice(['Arena.new(1000)', 'Arena.new(1000)', 'Heap {}'])}")
                    self.shapes.append("own")
                self.scopes.pop()
                self.home, self.can = before
                out += [f"{pad}{'if n > 0 ' if how == 'loop' else ''}{{", *inner, f"{pad}}}"]
                if own:
                    out.append(f"{pad}let _ = junk()")
            if how not in ("let", "var", "set"):
                self.shapes.append(how)
        return out

    def text(self):
        r, k = self.r, self.k
        outer = Home()
        x, far = Node(1, outer), Node(2, outer)
        self.home, self.can, self.homes, self.owner, self.free = Home(), True, [], {}, set()
        self.scopes = [{"x": ("ref", x), "far": ("ref", far)}]
        short = r.choice(["Arena.new(1000)", "Arena.new(1000)", "Heap {}"])
        body = self.lines(0, r.randint(3, 9))
        text, found = self.ref()
        self.home.ended = True
        self.expected = self.seen(x) + self.seen(far) + self.seen(found) + filled.JUNK
        said = [f"fn case{k}_short(x: Ref<Node>, far: Ref<Node>, n: usize) -> Ref<Node> {{", f"    provide Alloc = {short}", *body, f"    {text}", "}"]
        said.append(f"fn case{k}() -> usize needs Alloc {{ let x = node(1); let far = node(2); let r = case{k}_short(x, far, 1); let j = junk(); seen(r) + j + seen(x) + seen(far) }}")
        return said


filled.HEAD, filled.Case, filled.RETURNED, filled.KEEP = HEAD, Found, 0, filled.KEEP.with_name("dreamfuzz-found")

if __name__ == "__main__":
    filled.main()
