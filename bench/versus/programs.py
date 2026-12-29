import re

from build import ENDINGS, HERE, build_all, job
from measure import Row, once

OLD = HERE.parent / "programs"
FELT = {"json": (4, 5), "hash_map": (4, 5), "word_count": (4, 4), "string_building": (4, 5), "sort_ints": (3, 4), "sort_strings": (3, 4), "log_analyzer": (4, 4), "lru": (3, 3), "binary_trees": (3, 4)}
SMALL = {
    "binary_trees": 15, "crc32": 20000000, "dijkstra": 30000, "errors": None, "fannkuch": 9, "hash_map": 200000, "json": 10000, "log_analyzer": 150000,
    "lru": 500000, "mandelbrot": 300, "matmul": 200, "nbody": 300000, "nqueens": 11, "regexes": 2000000, "sha256": 5000000, "sieve": 3000000,
    "sort_ints": 100000, "sort_strings": 40000, "spectral_norm": 500, "string_building": 20000, "word_count": 1500000,
}
FUSED = ("mandelbrot", "nbody", "spectral_norm")


def source(who, name):
    own = HERE / f"programs/{name}{ENDINGS[who]}"
    return own if own.exists() else OLD / own.name


def near(a, b):
    x, y = a.split(), b.split()
    try:
        return len(x) == len(y) and all(p == q or abs(float(p) - float(q)) <= 1e-6 * abs(float(q)) for p, q in zip(x, y))
    except ValueError:
        return False


def right(who, name, path, size=None, unfused=False):
    out = path.parent / f"{path.name}.out"
    once([path, *([size] if size else [])], out=out)
    said = out.read_text()
    if size:
        return said
    own = HERE / "programs" / f"{name}.{who}.expect"
    wanted = (own if own.exists() and not unfused else OLD / f"{name}.expect").read_text()
    if said != wanted and not (who in ("clang", "gcc") and near(said, wanted)):
        print(f"{who} {name}: wrong output")
        return None
    return said


def names(pattern):
    return [n for n in SMALL if re.search(pattern, n)]


def run(o):
    chosen = names(o.row)
    jobs = [job(w, source(w, n), f"programs/{n}") for n in chosen for w in o.who]
    if not o.quick:
        jobs += [job(w, source(w, n), f"programs/{n}", "profile", learn=[str(SMALL[n])] if SMALL[n] else []) for n in chosen for w in ("clang", "gcc")]
        jobs += [job(w, source(w, n), f"programs/{n}", "unfused") for n in chosen if n in FUSED for w in ("clang", "gcc")]
    good = build_all(jobs)
    rows = []
    for n in chosen:
        felt, touch = FELT.get(n, (2, 3))
        time = Row("programs", n, "ms", felt, touch)
        peak = Row("memory", n, "MB", 2, touch)
        size = Row("size", n, "kB", 1, 2)
        entries = [(who if mode == "release" else f"{who}-{mode}", out) for who, s, out, mode, _ in good if s.stem == n]
        entries = [e for e in entries if right(e[0].split("-")[0], n, e[1], unfused=e[0].endswith("-unfused")) is not None]
        for r in range(o.rounds):
            for who, path in entries[r % len(entries):] + entries[:r % len(entries)]:
                _, cpu, most = once([path])
                time.add(who, cpu * 1000)
                peak.add(who, most)
        for who, path in entries:
            size.add(who, path.stat().st_size / 1000)
        rows += [time, peak, size]
    return rows


def debug(o):
    chosen = [n for n in names(o.row) if SMALL[n]]
    good = build_all([job(w, source(w, n), f"programs/{n}", "debug") for n in chosen for w in o.who])
    rows = []
    for n in chosen:
        row = Row("debug", n, "ms", 3, FELT.get(n, (2, 3))[1])
        entries = [(who, out) for who, s, out, _, _ in good if s.stem == n]
        for r in range(max(3, o.rounds // 2)):
            for who, path in entries:
                row.add(who, once([path, SMALL[n]])[1] * 1000)
        rows.append(row)
    return rows
