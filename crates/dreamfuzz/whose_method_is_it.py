import collections
import concurrent.futures as cf
import itertools
import os
import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
BEFORE = os.environ.get("BEFORE")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-whose-method-"))
STD = {
    "json.Json": "write to_json to_json_pretty",
    "pack.Pack": "pack",
    "hash.Hash": "hash text",
    "sample.Sample": "write_code",
    "fmt.Display": "fmt fmt_with to_string",
    "fmt.Debug": "debug",
    "shader.Color": "shown",
    "shader.Held": "read_on_card count_on_card",
    "str.Pattern": "matches_in find_in prefix_len count_in",
    "num.Int": "widen magnitude count_ones swap_bytes",
    "num.Float": "sqrt fract",
    "iter.Iter": "next map",
    "traits.Eq": "eq every_place",
    "traits.Ord": "cmp clamp",
    "traits.Clone": "clone",
    "traits.Add": "add",
    "traits.BitAnd": "bit_and",
    "traits.Neg": "neg",
    "traits.Index": "index",
    "traits.Letter": "undelivered",
    "types.Downcast": "type_id downcast",
}
ALWAYS = {"hash.Hash", "fmt.Display", "fmt.Debug", "num.Int", "num.Float", "iter.Iter", "traits.Eq", "traits.Ord", "traits.Clone", "traits.Add", "traits.BitAnd", "traits.Neg", "traits.Index"}
SEEN = {
    "nothing of std": "",
    "its module": "use std.{module}\n",
    "its name": "use std.{module}.{name}\n",
    "another name": "use std.{module}.{name} as Theirs\n",
    "another file": "",
}
TYPES = {
    "u32": "7u32",
    "f64": "1.5",
    "bool": "true",
    "char": "'x'",
    "str": '"ab"',
    "String": '"ab".to_string()',
    "Vec<u8>": "made()",
    "(u32, u32)": "(1u32, 2u32)",
    "u32?": "Some(3u32)",
    "Own": "Own { n: 1 }",
    "Told": "Told { n: 1 }",
}
GIVEN = {
    "each type": lambda m: "".join(f"impl Mine for {t} {{ fn {m}(self) -> u32 {{{ 71 }}} }}\n" for t in TYPES),
    "all types": lambda m: f"impl<T> Mine for T {{ fn {m}(self) -> u32 {{ 71 }} }}\n",
}
CALLED = {
    "a value": ("", "    let x: {t} = {v}\n    x.{m}()\n"),
    "a literal": ("", "    ({v}).{m}()\n"),
    "a field": ("", "    let h = Holds {{ x: {v}, k: 1u8 }}\n    h.x.{m}()\n"),
    "a parameter": ("", "    fn inner(x: {t}) -> u32 {{ x.{m}() }}\n    inner({v})\n"),
    "a bound": ("", "    fn inner<T: Mine>(x: T) -> u32 {{ x.{m}() }}\n    inner({v})\n"),
    "a closure": ("", "    let f = |x: {t}| x.{m}()\n    f({v})\n"),
    "its trait": ("", "    let x: {t} = {v}\n    Mine.{m}(x)\n"),
}
HEAD = "struct Own { n: u32 }\n@derive(Eq, Ord, Hash, Clone, Debug)\nstruct Told { n: u32 }\nstruct Holds<T> { x: T, k: u8 }\nfn made() -> Vec<u8> needs Alloc { [1, 2] }\n"
EVERY = [(trait, m, seen, given) for trait, names in STD.items() for m in names.split() for seen in SEEN for given in GIVEN]
EACH = [(t, how) for t in TYPES for how in CALLED]


def program(case, left):
    trait, m, seen, given = case
    module, name = trait.rsplit(".", 1)
    head = HEAD.replace("@derive(Eq, Ord, Hash, Clone, Debug)\n", "") if trait in ALWAYS else HEAD
    lines = SEEN[seen].format(module=module, name=name)
    if seen == "another file":
        lines += "use beside\n"
    code = lines + head + f"trait Mine {{ fn {m}(self) -> u32 }}\n" + GIVEN[given](m)
    places = []
    for k in left:
        t, how = EACH[k]
        start = code.count("\n") + 1
        code += f"fn f{k}() -> u32\n    needs Alloc\n{{\n" + CALLED[how][1].format(t=t, v=TYPES[t], m=m) + "}\n"
        places.append((start, code.count("\n"), k))
    code += "fn main() needs Alloc, Out {\n" + "".join(f'    Out.println("{k} {{f{k}()}}")\n' for k in left) + "}\n"
    return code, places


def told(compiler, folder, case):
    folder.mkdir(parents=True, exist_ok=True)
    trait = case[0]
    module, name = trait.rsplit(".", 1)
    (folder / "beside.dream").write_text(f"use std.{module}.{name}\npub fn beside<T: {name}>(x: T) -> bool {{ true }}\n" if name not in ("Add", "BitAnd", "Index", "Iter") else f"use std.{module}.{name}\n")
    env = {**os.environ, "NO_COLOR": "1", "DREAM_DIAGNOSTICS": "text", "DREAM_VERIFY": "1"}
    left, said = list(range(len(EACH))), {}
    file = folder / "p.dream"
    for _ in range(6):
        code, places = program(case, left)
        file.write_text(code)
        ran = subprocess.run([compiler, "run", "--no-cache", "--debug", str(file)], capture_output=True, text=True, env=env, timeout=300)
        if ran.returncode == 0:
            for line in ran.stdout.splitlines():
                k, _, value = line.partition(" ")
                said[int(k)] = ("printed", value)
            return said, ""
        found = {}
        for kind, line in re.findall(r"^error\[(E\d+)\][^\n]*\n\s+--> [^\n]*p\.dream:(\d+):", ran.stderr, re.M):
            for a, b, k in places:
                if a <= int(line) <= b:
                    found[k] = kind if kind == "E0241" else found.get(k, kind)
        if not found:
            return said, ran.stderr[:1500] or f"exit {ran.returncode}"
        said.update({k: ("refused", kind) for k, kind in found.items()})
        left = [k for k in left if k not in found]
    return said, "never ends"


def look(at):
    case = EVERY[at]
    new, broken = told(DREAM, KEEP / str(at), case)
    old = told(BEFORE, KEEP / f"{at}b", case)[0] if BEFORE else {}
    found = []
    if broken:
        return [("BROKEN", case, broken)]
    named = case[2] in ("its name", "another name") or case[0] in ALWAYS
    for k, (what, value) in sorted(new.items()):
        full = (*case, *EACH[k])
        if what == "printed" and value != "71":
            kind = "WRONG"
        elif what == "printed":
            kind = "right"
        elif EACH[k][1] in ("its trait", "a bound"):
            kind = "REFUSED"
        elif value == "E0241":
            kind = "both named" if named else "AMBIGUOUS"
        else:
            kind = "refused"
        if k in old and old[k][0] != what:
            kind = f"{kind} (new)" if what == "printed" else "NEWLY REFUSED"
        elif k in old and what == "printed" and old[k] != new[k]:
            kind = "CHANGED"
        found.append((kind, full, f"{what} {value}, before {old.get(k)}"))
    return found


def main():
    part, parts = map(int, (os.environ.get("PART") or "0/1").split("/"))
    chosen = range(len(EVERY))[part::parts]
    counts, shown = collections.Counter(), collections.Counter()
    show = os.environ.get("SHOW")
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS") or os.cpu_count())) as pool:
        for found in pool.map(look, chosen):
            for kind, case, why in found:
                counts[kind] += 1
                if any(c.isupper() for c in kind.replace("(new)", "")) or show == kind:
                    shown[kind] += 1
                    if shown[kind] <= int(os.environ.get("MOST") or 12):
                        print(kind, case, why, flush=True)
    print(f"{sum(counts.values())} programs,", dict(counts))
    sys.exit(any(k.split()[0] in ("WRONG", "BROKEN", "AMBIGUOUS", "CHANGED", "NEWLY") for k in counts))


main()
