import collections, concurrent.futures, os, pathlib, random, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-filled-through-a-bound-"))
EACH = 100
HOLDS = ["{}", "Vec<{}>", "Option<{}>", "({0}, {0})", "[{}; 2]", "(u8, {})", "Pair<{}>"]
MOST = 3000

HEAD = """use std.alloc.Heap
struct Pair<A> { a: A, b: u8 }
trait Fill<V: Owned>: Owned {
    fn make(self) -> V needs Alloc
    fn fill(self, view: V from Alloc, n: usize) needs Alloc
}
"""


def program(r):
    traits, names = r.choice([1, 1, 2, 3, 4]), [f"P{i}" for i in range(r.choice([1, 2, 3, 5]))]
    text, fills, to = HEAD, {}, {}
    for i in range(traits):
        fills[i] = r.choice(HOLDS) if i == traits - 1 or r.random() < 0.5 else None
        for name in names:
            to[i, name] = ((i + 1) % traits if name == names[0] else r.randrange(traits), r.choice(HOLDS))
        body = "".join(f"    type {name}: E{to[i, name][0]}<{to[i, name][1].format('T')}>\n" for name in names)
        text += f"trait E{i}<T: Owned>{': Fill<' + fills[i].format('T') + '>' if fills[i] else ''} {{\n{body}}}\n"
    way, at, held, left = "C", 0, "X", r.choice([0, 1, 2, 3, 4, 5, 6])
    while left > 0 or fills[at] is None:
        name = r.choice(names) if left > 0 else names[0]
        way += f".{name}"
        at, holds = to[at, name]
        held, left = holds.format(held), left - 1
    view, is_right = fills[at].format(held), r.random() < 0.4
    if len(view) > MOST:
        return program(r)
    text += f"fn direct<X: Owned, C: E0<X>>(top: C, part: {way}, view: {view}{' from Alloc' if is_right else ''}) needs Alloc {{\n"
    return text + ("" if is_right else "    provide Alloc = Heap {}\n") + "    part.fill(view, 5)\n}\nfn main() { let _ = 1 }\n", is_right


def look_at(job):
    i, (text, is_right) = job
    path = KEEP / f"{i}.dream"
    path.write_text(text)
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, env=env, timeout=60)
    except subprocess.TimeoutExpired:
        return "NO ANSWER AFTER 60 SECONDS", path, ""
    said = r.stdout + r.stderr
    codes = set(re.findall(r"error (E\d+)", said))
    if is_right:
        return ("RIGHT REFUSED" if codes or r.returncode else "right accepted"), path, said
    return ("wrong refused" if codes == {"E0520"} else "OTHERWISE REFUSED" if codes else "WRONG ACCEPTED"), path, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    r = random.Random(int((os.environ.get("PART") or "0/1").split("/")[0]))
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
