import re

from build import ENDINGS, HERE, build_all, job
from measure import Row, meters
from setup import SOURCES

MIMALLOC = [f"-I{SOURCES}/mimalloc/include", f"-I{SOURCES}/verstable", "-DMIMALLOC", SOURCES / "mimalloc/mimalloc.o"]
PARTS = {
    "tails": ["map", "list", "alloc", "sleep"],
    "change": ["change"],
}


def felt(name):
    if name.endswith("/mean") or name == "change_time":
        return 3, 4
    if name.endswith("/worst") or name.endswith("one_in_1000000"):
        return 4, 3
    return 3, 3


def run(group):
    def measure(o):
        source = {w: HERE / f"living/living{ENDINGS[w]}" for w in o.who}
        jobs = [job(w, s, "living", c=[f"-I{SOURCES}/verstable"]) for w, s in source.items()]
        if "clang" in o.who:
            who, path, out, mode, _ = job("clang", source["clang"], "living")
            jobs.append((who, path, out.with_name("mimalloc"), mode, {"c": MIMALLOC}))
        good, rows = build_all(jobs), {}

        def row(name, unit):
            return rows.setdefault(name, Row(group, name, unit, *felt(name), typical=not name.endswith("/mean")))

        for part in PARTS[group]:
            meters(row, [(out.name, [out, part], {}) for _, _, out, _, _ in good], 2 if o.quick else o.rounds)
        return [r for r in rows.values() if re.search(o.row, r.name)]

    return measure
