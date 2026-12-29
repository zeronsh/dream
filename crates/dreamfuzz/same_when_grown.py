import concurrent.futures, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-same-when-grown-"))
SIZES = [3, 60, 70, 250, 310, 1100]


def lines(n, one):
    return "\n".join(one(i) for i in range(n))


PART = """use std.lock.Lock
use std.alloc.Heap
trait Part: Owned { type View: Owned
    fn make(self) -> Self.View needs Alloc
    fn fill(self, view: Self.View from Alloc, n: usize) needs Alloc }
struct One { n: u32 }
impl Part for One { type View = Lock<String>
    fn make(self) -> Lock<String> needs Alloc { Lock.new("abc".to_string()) }
    fn fill(self, view: Lock<String> from Alloc, n: usize) needs Alloc { view.change(|mut p| { p = "abc and {n}".to_string() }) } }
"""

FILLED = """
    provide Alloc = Heap {}
    part.fill(view, 5)
}
fn main() needs Alloc, Out { let v = One { n: 1 }.make(); GO; v.change(|mut p| Out.println("{p}")) }
"""

GIVES = """use std.alloc.Heap
trait Gives<T> { fn give(self) -> T from self }
struct Own { s: String }
impl Gives<str> for Own { fn give(self) -> str from self { self.s } }
struct Far<T> { g: any Gives<T> }
"""

SEEN = """@noinline
fn call<T>(a: App<T>) -> T { a.far.g.give() }
fn main() needs Out {
    provide Alloc = Heap {}
    let own = Own { s: "a text of its own {1}".to_string() }
    let r = WHERE
    let o = "another text here {2}".to_string()
    Out.println("{r} {o}")
}
"""

ODD = """struct Odd { a: i64, b: i64 }
impl Eq for Odd { fn eq(self, other: Odd) -> bool { self.a == other.a && self.b == other.b } }
impl Ord for Odd { fn cmp(self, other: Odd) -> Ordering { self.a.cmp(other.a) } }
trait Counted { fn count(self) -> i64 }
"""

PROMISED = """
fn compared<T: Ord, K: Counted>(x: T, y: T, k: K) -> i64
    ensures result == 1 || k.count() == 5
{ if x < y || y < x || x == y { 1 } else { 0 } }
fn main() needs Out {
    Out.println("{compared(1, 2, S0 { x: 1 })}")
    Out.println("{compared(Odd { a: 1, b: 1 }, Odd { a: 1, b: 2 }, S0 { x: 1 })}")
}
"""


def bounds(n):
    own = lines(n, lambda i: f"trait Q{i} {{}}\nimpl Q{i} for u32 {{}}")
    return PART + own + f"\nfn direct<D: {' + '.join(f'Q{i}' for i in range(n))}, C: Part>(d: D, part: C, view: C.View) {{" + FILLED.replace("GO", "direct(1u32, One { n: 1 }, v)")


def supertraits(n):
    own = "trait L0: Part {}\nimpl L0 for One {}\n" + lines(n - 1, lambda i: f"trait L{i + 1}: L{i} {{}}\nimpl L{i + 1} for One {{}}")
    return PART + own + f"\nfn direct<C: L{n - 1}>(part: C, view: C.View) {{" + FILLED.replace("GO", "direct(One { n: 1 }, v)")


def fields(n, of):
    return lines(n, lambda i: f"struct W{i}<T> {{ t: Option<T> = None }}") + "\n", ", ".join(f"w{i}: W{i}<{of}> = W{i} {{}}" for i in range(n))


def shown(where):
    def text(n):
        types, all_fields = fields(n, "T")
        return GIVES + types + f"struct App<T> {{ {all_fields}, far: Far<T> }}\n" + SEEN.replace("WHERE", where)
    return text


def hidden(n):
    types, all_fields = fields(n, "C")
    return PART + types + f"""struct Far<T> {{ view: T }}
trait Program: Owned {{ fn number(self) -> usize }}
struct Same<C: Part> {{ {all_fields}, far: Far<C.View> }}
impl<C: Part> Program for Same<C> {{ fn number(self) -> usize {{ 1 }} }}
fn same<C: Part>(part: C) -> any Program needs Alloc {{ Same<C> {{ far: Far {{ view: part.make() }} }} }}
fn main() needs Alloc {{ _ = same(One {{ n: 1 }}) }}
"""


def ways(n):
    return next(k for at, k in ((3, 1), (60, 2), (70, 3), (250, 5), (310, 8), (1100, 12)) if n <= at)


def leading(n):
    return "\n".join(f"    type T{i}: Expr" for i in range(ways(n)))


def expression(n):
    given = " ".join(f"type T{i} = Leaf;" for i in range(ways(n))).replace(";", "\n   ")
    return f"""trait Expr {{
{leading(n)}
    fn value(self) -> i64
}}
struct Leaf {{ n: i64 }}
impl Expr for Leaf {{
    {given}
    fn value(self) -> i64 {{ self.n }}
}}
fn sum<A: Expr, B: Expr>(a: A, b: B) -> i64 {{ a.value() + b.value() }}
fn main() needs Out {{ Out.println("{{sum(Leaf {{ n: 3 }}, Leaf {{ n: 4 }})}} in all") }}
"""


def cell_of_an_expression(at):
    def text(n):
        far = at.replace("LAST", f"T{ways(n) - 1}")
        given = "\n    ".join(f"type T{i} = One" for i in range(ways(n)))
        own = f"trait Expr: Part {{\n{leading(n)}\n}}\nimpl Expr for One {{\n    {given}\n}}\n"
        return PART + own + f"fn direct<C: Expr>(top: C, part: {far}, view: {far}.View) {{" + FILLED.replace("GO", "direct(One { n: 2 }, One { n: 1 }, v)")
    return text


def with_wider_items(n):
    text = PART.replace("trait Part:", "trait Part<X>:").replace("impl Part", "impl<X> Part<X>")
    own = "\n".join(f"    type T{i}: Expr<{'Vec<' * (i + 1)}T{'>' * (i + 1)}>" for i in range(ways(n)))
    given = "\n".join(f"    type T{i} = One" for i in range(ways(n)))
    own = f"trait Expr<T> {{\n{own}\n}}\nimpl<T> Expr<T> for One {{\n{given}\n}}\n"
    called = "fn direct<D: Expr<u8, T0 = One>, C: Part<One>>(top: D, part: C, view: C.View from Alloc) needs Alloc {\n    part.fill(view, 5)\n}\n"
    return text + own + called + FILLED[FILLED.index("fn main()"):].replace("One { n: 1 }.make()", 'Lock.new("abc".to_string())').replace("GO", "direct(One { n: 2 }, One { n: 1 }, v)")


def behind_supertraits(n):
    steps = ways(n) + 2
    own = lines(steps, lambda i: f"trait M{i}<T>: Part {{ type P: S{i + 1}<[T; 2]> }}\nimpl<T> M{i}<T> for One {{ type P = One }}")
    own += "\n" + lines(steps, lambda i: f"trait S{i}<T>: M{i}<[T; 2]> {{}}\nimpl<T> S{i}<T> for One {{}}")
    far = "C" + ".P" * steps
    own += f"\ntrait S{steps}<T>: Part {{}}\nimpl<T> S{steps}<T> for One {{}}\n"
    return PART + own + f"fn direct<C: S0<u8>>(top: C, part: {far}, view: {far}.View) {{" + FILLED.replace("GO", "direct(One { n: 2 }, One { n: 1 }, v)")


def rows(n):
    wraps = lines(ways(n), lambda i: f"struct W{i}<T> {{ t: T, n: usize }}")
    more = lines(ways(n), lambda i: f"    fn wrapped{i}(self) -> any Rows<W{i}<T>> needs Alloc")
    return f"""{wraps}
trait Rows<T> {{
    fn each(self, f: fn(T) -> usize) -> usize
    fn first(self) -> T from self
    fn chunks(self, n: usize) -> any Rows<Vec<T>> needs Alloc
{more}
}}
"""


def counted(n):
    return rows(n) + """fn count<T>(rows: any Rows<T>) -> usize { rows.each(|_| 1) }
fn both<T>(rows: any Rows<T>, n: usize) -> usize needs Alloc { rows.each(|_| 1) + rows.chunks(n).each(|x| x.len) }
fn main() needs Out { Out.println("7 in all") }
"""


def first_of_rows(where, takes="<T>(rows: any Rows<T>)"):
    def text(n):
        more = lines(ways(n), lambda i: f'    fn wrapped{i}(self) -> any Rows<W{i}<str>> needs Alloc {{ panic("none") }}')
        own = f"""impl Rows<str> for Own {{
    fn each(self, f: fn(str) -> usize) -> usize {{ f("one") }}
    fn first(self) -> str from self {{ self.s }}
    fn chunks(self, n: usize) -> any Rows<Vec<str>> needs Alloc {{ panic("none") }}
{more}
}}
"""
        call = f"@noinline\nfn call{takes} -> T {{ rows.first() }}\n"
        return "use std.alloc.Heap\nstruct Own { s: String }\n" + rows(n) + own + call + SEEN[SEEN.index("fn main()"):].replace("WHERE", where)
    return text


def promised(n):
    return ODD + lines(n, lambda i: f"struct S{i} {{ x: i64 }}\nimpl Counted for S{i} {{ fn count(self) -> i64 {{ self.x }} }}") + PROMISED


SHAPES = {
    "a cell filled behind many bounds": (bounds, "E0520"),
    "a cell filled behind many supertraits": (supertraits, "E0520"),
    "a view that ended, of the last of many fields": (shown('{ let short = Own { s: "a text of its own {3}".to_string() }; call(App { far: Far { g: short } }) }'), "E0503"),
    "a view that lives, of the last of many fields": (shown("call(App { far: Far { g: own } })"), "a text of its own 1 another text here 2"),
    "a cell hidden in the last of many fields": (hidden, "E0505"),
    "a broken promise that asks one of many": (promised, "relies on laws that `Odd` breaks"),
    "types that lead on to others of their own": (expression, "7 in all"),
    "a cell filled behind types that lead on": (cell_of_an_expression("C"), "E0520"),
    "a cell filled far behind types that lead on": (cell_of_an_expression("C.LAST.T0"), "E0520"),
    "a type that is each of its own over larger items": (with_wider_items, "abc and 5"),
    "a cell filled far behind supertraits over larger items": (behind_supertraits, "E0520"),
    "a trait that gives itself over larger items": (counted, "7 in all"),
    "a view that ended, of a trait that gives itself over larger items": (first_of_rows('{ let short = Own { s: "a text of its own {3}".to_string() }; call(short) }'), "E0503"),
    "a view that ended, of a bound that gives itself over larger items": (first_of_rows('{ let short = Own { s: "a text of its own {3}".to_string() }; call(short) }', "<T, R: Rows<T>>(rows: R)"), "E0503"),
    "a view that lives, of a bound that gives itself over larger items": (first_of_rows("call(own)", "<T, R: Rows<T>>(rows: R)"), "a text of its own 1 another text here 2"),
    "a view that lives, of a trait that gives itself over larger items": (first_of_rows("call(own)"), "a text of its own 1 another text here 2"),
}


def look_at(job):
    name, n = job
    make, wanted = SHAPES[name]
    path = KEEP / f"{re.sub(r'[^a-z]+', '_', name)}_{n}.dream"
    path.write_text(make(n))
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, "run", "--no-cache", str(path)], capture_output=True, text=True, env=env, timeout=60)
    except subprocess.TimeoutExpired:
        return name, n, "no answer after 60 seconds"
    said = r.stdout + r.stderr
    codes = set(re.findall(r"error (E\d+)", said))
    is_right = codes == {wanted} if re.fullmatch(r"E\d+", wanted) else wanted in said and not codes
    if is_right:
        path.unlink()
    return name, n, "" if is_right else f"{path}: {said[:300]}"


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    jobs = [(name, n) for name in SHAPES for n in SIZES]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count())) as pool:
        wrong = [found for found in pool.map(look_at, jobs) if found[2]]
    for name, n, why in wrong:
        print(f"WRONG at {n}: {name}: {why}".replace("\n", " / "))
    print(f"{len(jobs)} programs, {len(wrong)} wrong")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
