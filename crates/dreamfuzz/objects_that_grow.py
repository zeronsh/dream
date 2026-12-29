import collections, concurrent.futures, os, pathlib, random, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-objects-that-grow-"))
EACH = 60
MOST_SECONDS = 20
GROWS = ["({0}, {0})", "Vec<{0}>", "Option<{0}>", "Two<{0}>", "[{0}; 2]", "(u8, {0})", "Two<Vec<{0}>>", "{0}"]

HEAD = """use std.alloc.Heap
struct Two<T> { a: T, b: T }
struct Holds { n: usize }
"""

USES = {
    "asks it": (True, "fn use_it<T, R: R0<T>>(r: R) -> usize {{ r.len0() }}\n"),
    "asks what it gives": (True, "fn use_it<T, R: R0<T>>(r: R) -> usize needs Alloc {{ r.next0_0().len{to}() }}\n"),
    "asks an object": (True, "fn use_it<T>(r: any R0<T>) -> usize needs Alloc {{ r.next0_0().len{to}() + r.len0() }}\n"),
    "hands it out": (True, "fn use_it<T, R: R0<T>>(r: R) -> any R{to}<{of}> from (r, Alloc) needs Alloc {{ r.next0_0() }}\n"),
    "holds it": (True, "struct Kept<T> {{ r: any R0<T>, n: usize }}\nfn use_it<T>(k: Kept<T>) -> usize {{ k.r.len0() + k.n }}\n"),
    "tells of an object": (True, "fn use_it<T>(r: any R0<T>) -> str from r {{ r.name0() }}\n"),
    "tells and names another": (False, "fn use_it<T>(r: any R0<T>, o: [u8]) -> str from o {{ r.name0() }}\n"),
    "hands it out and names another": (False, "fn use_it<T, R: R0<T>>(r: R, o: [u8]) -> any R{to}<{of}> from o needs Alloc {{ r.next0_0() }}\n"),
    "tells of what has ended": (False, "fn use_it<T, R: R0<T>>(r: R) -> str from r needs Alloc {{ r.next0_0().name{to}() }}\n"),
    "out of a Heap": (False, "fn use_it<T, R: R0<T>>(r: R) -> any R{to}<{of}> from (r, Alloc) needs Alloc {{ provide Alloc = Heap {{}}\n    r.next0_0() }}\n"),
}


def program(r):
    traits = r.choice([1, 1, 2, 2, 3])
    text, first = HEAD, None
    has_impl = r.random() < 0.6
    for i in range(traits):
        body = impl = ""
        for k in range(r.choice([1, 1, 2, 3])):
            to = (i + 1) % traits if k == 0 else r.randrange(traits)
            of = r.choice(GROWS).format("T")
            first = first or (to, of)
            says = f"fn next{i}_{k}(self) -> any R{to}<{of}> from self needs Alloc"
            body += f"    {says}\n"
            impl += f"    {says} {{ Holds {{ n: self.n / 2 }} }}\n"
        body += f"    fn len{i}(self) -> usize\n    fn name{i}(self) -> str from self\n"
        impl += f"    fn len{i}(self) -> usize {{ self.n }}\n    fn name{i}(self) -> str from self {{ \"a name\" }}\n"
        text += f"trait R{i}<T> {{\n{body}}}\n" + (f"impl<T> R{i}<T> for Holds {{\n{impl}}}\n" if has_impl else "")
    use = r.choice(list(USES))
    is_right, code = USES[use]
    return text + code.format(to=first[0], of=first[1]) + "fn main() { let _ = 1 }\n", use, is_right


def look_at(job):
    i, (text, use, is_right) = job
    path = KEEP / f"{i}.dream"
    path.write_text(text)
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "short", "DREAM_VERIFY": "1"}
    try:
        r = subprocess.run([DREAM, "check", "--no-cache", str(path)], capture_output=True, text=True, env=env, timeout=MOST_SECONDS)
    except subprocess.TimeoutExpired:
        return "NO ANSWER", use, path, ""
    said = r.stdout + r.stderr
    codes = set(re.findall(r"error (E\d+)", said))
    if is_right:
        return ("RIGHT REFUSED" if codes or r.returncode else "right accepted"), use, path, said
    return ("wrong refused" if codes and codes <= {"E0503", "E0504", "E0505"} else "OTHERWISE REFUSED" if codes else "WRONG ACCEPTED"), use, path, said


def main():
    KEEP.mkdir(parents=True, exist_ok=True)
    r = random.Random(int((os.environ.get("PART") or "0/1").split("/")[0]))
    jobs = list(enumerate(program(r) for _ in range(EACH)))
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS") or 6)) as pool:
        found = list(pool.map(look_at, jobs))
    print(dict(collections.Counter(kind for kind, *_ in found)))
    bad = [x for x in found if x[0].isupper()]
    for kind, use, path, said in bad:
        print(f"{kind}: {use}: {path}: {said[:300]}".replace("\n", " / "))
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
