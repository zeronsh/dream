import json, math, pathlib

from build import RIVALS
from measure import Row
from setup import PLACE

ORDER = ["dream", *RIVALS]
HERE = "every program written for this comparison"
CRATES = "Rust also uses the crates people take: base64-simd, bumpalo, crc32fast, crossbeam-channel, fast-float2, flate2 with zlib-rs, foldhash, hashbrown, itoa, memchr, rayon, regex, serde, sha2, simdutf8, sonic-rs, zmij, zstd"
WRITTEN = {
    "programs": "Dream, Rust and C from bench/programs, the others written for this comparison after them",
    "memory": "the peaks of the runs of the group programs; json takes its memory in Dream from an Arena for the first list and one for each round, in Rust, C and Blood from what the language gives by itself, in Zig from an ArenaAllocator for each list and its std.process.Init.gpa for the texts, in Odin from a virtual.Arena for each list and its default heap for the first text",
    "arm": "the programs of the groups programs and patterns",
    "library": f"{HERE}; C calls libdeflate, zstd, yyjson, xxHash, simdutf, Verstable and klib; {CRATES}; gzip against Blood: the file of Dream is 2 % smaller, at equal size both take equally long",
    "documents": f"{HERE}; C calls yyjson and PCRE2 with its JIT; {CRATES}",
    "tails": f"{HERE}; C with Verstable, clang-mimalloc with the allocator of Daan Leijen",
    "change": f"{HERE}; C with Verstable, clang-mimalloc with the allocator of Daan Leijen",
    "tasks": f"{HERE}; channel: gcc and clang ask whether other threads run and would lock, as Dream does, gcc-of-one-thread has a queue that no other thread may touch; channel_of_threads: gcc and clang sleep when nothing comes and can be closed, as Dream does, clang-that-only-spins never sleeps and can not be closed",
    "net": "servers written for this comparison over what each language has: hyper and tokio, http.zig of Karl Seguin, odin-http of Laytan Laats, std of Blood",
    "people": "all by the authors of the tools: ripgrep of Andrew Gallant, fd of David Peter, jaq of Michael Faerber, jq of Stephen Dolan and others, bgrep, bfd and bjq of the makers of Blood, GNU grep and find, mawk, gawk; Dream: apps/ of this repository",
}


def short(v):
    if v == 0:
        return "0"
    return f"{v:.0f}" if v >= 1000 else f"{v:.1f}" if v >= 100 else f"{v:.2f}" if v >= 1 else f"{v:.3f}"


def weight(row):
    return math.log(max(row.ratio(row.best()), 1)) * row.felt * row.touch


def line(row):
    cells = "".join(f"{short(row.value(w)) if w in row.samples else '-':>9}" for w in ORDER)
    if row.verdict() in ("missing", "alone"):
        return f"{row.group + '/' + row.name:<44}{row.unit:>6}{cells}  {row.verdict()}"
    best = row.best()
    noise = 100 * (row.spread("dream") + row.spread(best))
    extra = "".join(f"  {w} {short(row.value(w))}" for w in row.samples if w not in ORDER)
    return f"{row.group + '/' + row.name:<44}{row.unit:>6}{cells}{row.ratio(best):>8.2f} {row.verdict():<5}{best:<6}±{noise:.0f}%{extra}"


def head():
    return f"{'row':<44}{'unit':>6}" + "".join(f"{w:>9}" for w in ORDER) + f"{'ratio':>8} against the best"


def show(rows):
    kinds = {k: [r for r in rows if r.verdict() == k] for k in ("lost", "even", "won", "missing", "alone")}
    for kind, order in (("lost", lambda r: -weight(r)), ("even", None), ("won", lambda r: r.ratio(r.best())), ("missing", None), ("alone", None)):
        chosen = sorted(kinds[kind], key=order) if order else kinds[kind]
        if chosen:
            print(f"\n{kind}: {len(chosen)}\n{head()}")
            print("\n".join(line(r) for r in chosen))
    judged = kinds["lost"] + kinds["even"] + kinds["won"]
    print()
    for who in RIVALS:
        both = [r for r in judged if who in r.samples]
        if both:
            mean = math.exp(sum(math.log(max(r.ratio(who), 1e-6)) for r in both) / len(both))
            print(f"against {who:<6} {len(both):>4} rows, geometric mean {mean:.2f}, behind in {sum(r.ratio(who) > 1.03 for r in both)}")
    for group in dict.fromkeys(r.group for r in rows):
        print(f"{group}: {WRITTEN.get(group, HERE)}")
    print(f"against the best {len(judged)} rows: {len(kinds['won'])} won, {len(kinds['even'])} even, {len(kinds['lost'])} lost")


def keep(rows, name):
    folder = PLACE / "results"
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / f"{name}.json"
    old = json.loads(path.read_text()) if path.exists() else {}
    old.update({f"{r.group}/{r.name}": r.kept() for r in rows})
    path.write_text(json.dumps(old, indent=1))
    return path


def load(path):
    rows = []
    for key, k in json.loads(pathlib.Path(path).read_text()).items():
        group, name = key.split("/", 1)
        row = Row(group, name, k["unit"], k["felt"], k["touch"], k["typical"])
        row.samples = k["samples"]
        rows.append(row)
    return rows
