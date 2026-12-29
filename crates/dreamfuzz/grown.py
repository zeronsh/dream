import concurrent.futures, os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-grown-"))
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


def promised(n):
    return ODD + lines(n, lambda i: f"struct S{i} {{ x: i64 }}\nimpl Counted for S{i} {{ fn count(self) -> i64 {{ self.x }} }}") + PROMISED


SHAPES = {
    "a cell filled behind many bounds": (bounds, "E0520"),
    "a cell filled behind many supertraits": (supertraits, "E0520"),
    "a view that ended, of the last of many fields": (shown('{ let short = Own { s: "a text of its own {3}".to_string() }; call(App { far: Far { g: short } }) }'), "E0503"),
    "a view that lives, of the last of many fields": (shown("call(App { far: Far { g: own } })"), "a text of its own 1 another text here 2"),
    "a cell hidden in the last of many fields": (hidden, "E0505"),
    "a broken promise that asks one of many": (promised, "relies on laws that `Odd` breaks"),
}


def look_at(job):
    name, n = job
    make, wanted = SHAPES[name]
    path = KEEP / f"{re.sub(r'[^a-z]+', '_', name)}_{n}.dream"
    path.write_text(make(n))
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, "run", "--no-cache", str(path)], capture_output=True, text=True, env=env, timeout=300)
    except subprocess.TimeoutExpired:
        return name, n, "no answer after 300 seconds"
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
