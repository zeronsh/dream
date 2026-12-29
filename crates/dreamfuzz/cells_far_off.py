import collections, concurrent.futures, os, pathlib, random, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-cells-far-off-"))
EACH = 40
GROWS = ["{}", "Vec<{}>", "Option<{}>", "({0}, {0})", "[{}; 2]"]
PARAMS = {0: "", 1: "<T>", 2: "<T, U>"}
GIVEN = {0: "", 1: "<u8>", 2: "<u8, u16>"}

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


def args(r, open_):
    if open_ == 0:
        return ""
    grown = r.choice(GROWS)
    if open_ == 1:
        return f"<{grown.format('T')}>"
    return "<" + r.choice([f"U, {grown.format('T')}", "T, U", f"{grown.format('U')}, T"]) + ">"


def program(r):
    traits, open_, last = r.choice([1, 1, 2, 3, 5, 18]), r.choice([0, 1, 2]), r.random() < 0.5
    names = [f"P{i}" for i in range(r.choice([1, 2, 3, 6]))]
    text, to = PART, {}
    for i in range(traits):
        for name in names:
            to[i, name] = (i + 1) % traits if name == names[0] else r.randrange(traits)
        body = "".join(f"    type {name}: E{to[i, name]}{args(r, open_)}\n" for name in names)
        text += f"trait E{i}{PARAMS[open_]}{': Part' if not last or i == traits - 1 else ''} {{\n{body}}}\n"
        text += f"impl{PARAMS[open_]} E{i}{PARAMS[open_]} for One {{\n" + "".join(f"    type {name} = One\n" for name in names) + "}\n"
    way, at = "C", 0
    for _ in range(r.choice([0, 1, 2, 3, 5, 8, 13])):
        name = r.choice(names)
        way, at = f"{way}.{name}", to[at, name]
    while last and at != traits - 1:
        way, at = f"{way}.{names[0]}", to[at, names[0]]
    beside, is_right = r.random() < 0.3, r.random() < 0.4
    params = f"{'d: D, ' if beside else ''}top: C, part: {way}, view: {way}.View{' from Alloc' if is_right else ''}"
    text += f"@noinline\nfn direct<{f'D: E0{GIVEN[open_]}, ' if beside else ''}C: E0{GIVEN[open_]}>({params}) needs Alloc {{\n"
    text += ("" if is_right else "    provide Alloc = Heap {}\n") + "    part.fill(view, 5)\n}\n"
    given = f"{'One { n: 3 }, ' if beside else ''}One {{ n: 2 }}, One {{ n: 1 }}, v"
    return text + f'fn main() needs Alloc, Out {{ let v = One {{ n: 1 }}.make(); direct({given}); v.change(|mut p| Out.println("{{p}}")) }}\n', is_right


def look_at(job):
    i, (text, is_right) = job
    path = KEEP / f"{i}.dream"
    path.write_text(text)
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, "run", "--no-cache", str(path)], capture_output=True, text=True, env=env, timeout=60)
    except subprocess.TimeoutExpired:
        return "NO ANSWER AFTER 60 SECONDS", path, ""
    said = r.stdout + r.stderr
    codes = set(re.findall(r"error (E\d+)", said))
    if codes == {"E0249"}:
        return "too large", path, said
    if is_right:
        return ("right accepted" if not codes and "abc and 5" in said else "RIGHT REFUSED"), path, said
    return ("wrong refused" if codes == {"E0520"} else "OTHERWISE REFUSED" if codes else "WRONG ACCEPTED"), path, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    part = int((os.environ.get("PART") or "0/1").split("/")[0])
    r = random.Random(part)
    jobs = list(enumerate(program(r) for _ in range(EACH)))
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(look_at, jobs))
    print(dict(collections.Counter(kind for kind, _, _ in found)))
    bad = [x for x in found if x[0].isupper()]
    for kind, path, said in bad:
        print(f"{kind}: {path}: {said[:300]}".replace("\n", " / "))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
