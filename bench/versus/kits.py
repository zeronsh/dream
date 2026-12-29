import re

import data
from build import ENDINGS, HERE, build_all, job
from measure import Row, meters
from setup import PLACE, SOURCES

MIMALLOC = [f"-I{SOURCES}/mimalloc/include", f"-I{SOURCES}/verstable", "-DMIMALLOC", SOURCES / "mimalloc/mimalloc.o"]
KITS = {
    "tails": ("living", ["map", "list", "alloc", "sleep", "list_prepared", "alloc_prepared"]),
    "change": ("living", ["change"]),
    "tasks": ("tasks", ["thread_start", "spawn_and_wait", "a_thousand_tasks", "channel", "channel_of_threads", "lock_alone", "lock_crowd", "spread_small", "spread_big", "spread_uneven"]),
    "patterns": ("patterns", ["interpreter", "callbacks", "shapes", "tree", "arena", "collector", "entities", "parser", "stream", "events", "boxes"]),
    "library": ("library", [
        "lines", "count_words", "find", "utf8", "lower", "replace", "read_ints", "write_ints", "read_floats", "write_floats",
        "gunzip", "unzstd", "gzip", "zstd", "crc32", "sha256", "hash", "to_base64", "from_base64",
        "sort_random", "sort_nearly", "sort_few", "sort_floats", "sort_strings", "sort_records",
        "map_insert", "map_hit", "map_miss", "map_shuffled", "map_iterate", "map_churn", "map_words", "tree_insert", "tree_find", "tree_range",
    ]),
    "files": ("disk", ["files"]),
    "documents": ("documents", ["json_twitter", "json_citm", "json_canada", "json_typed", "json_write", "regex_choice", "regex_word", "regex_pair", "regex_long"]),
}
AGREE = {"patterns", "library", "documents"}
SCRATCH = {"files"}
LIBRARY = [
    f"-I{SOURCES}/verstable", f"-I{SOURCES}/klib", f"-I{SOURCES}/simdutf/include", f"-I{SOURCES}/libdeflate", f"-I{SOURCES}/zstd/lib", f"-I{SOURCES}/yyjson/src", f"-I{SOURCES}/xxhash", "-D_GNU_SOURCE",
    SOURCES / "simdutf/simdutf.o", SOURCES / "libdeflate/libdeflate.a", SOURCES / "zstd/lib/libzstd.a", SOURCES / "yyjson/yyjson.o", "-lstdc++",
]
EXTRA = {
    "living": {"c": [f"-I{SOURCES}/verstable"]},
    "library": {"c": LIBRARY},
    "documents": {"c": [f"-I{SOURCES}/yyjson/src", f"-I{SOURCES}/pcre2/out/interface", SOURCES / "yyjson/yyjson.o", SOURCES / "pcre2/out/libpcre2-8.a"], "packages": {"regex": ""}},
}
MORE = {
    "living": [("clang", "mimalloc", {"c": MIMALLOC})],
    "tasks": [("gcc", "gcc-of-one-thread", {"c": ["-DONE_THREAD"]}), ("clang", "clang-that-only-spins", {"c": ["-DSPINNING"]})],
}
FELT = {
    "tails": {"/mean": (3, 4), "/worst": (4, 3), "one_in_1000000": (4, 3)},
    "change": {"after_change": (4, 4), "all_freed": (3, 4), "change_time": (3, 4)},
    "tasks": {"thread_start": (1, 2), "lock": (3, 4), "spread_small": (4, 3), "spread": (4, 4)},
}


def scratch():
    (PLACE / "scratch").mkdir(exist_ok=True)
    return PLACE / "scratch"


def felt(group, name):
    return next((v for k, v in FELT.get(group, {}).items() if k in name), (3, 3))


def entries(folder, who, mode="release"):
    jobs = []
    for w in who:
        source = HERE / f"{folder}/{folder}{ENDINGS[w]}"
        extra = dict(EXTRA.get(folder, {}))
        if w == "rust" and not source.exists():
            source, extra = HERE / f"crates/src/bin/{folder}.rs", {"crate": "crates"}
        if source.exists():
            jobs.append(job(w, source, folder, mode, **extra))
    for language, name, extra in MORE.get(folder, []):
        if language in who and mode == "release":
            w, path, out, _, _ = job(language, HERE / f"{folder}/{folder}{ENDINGS[language]}", folder)
            jobs.append((w, path, out.with_name(name), mode, extra))
    return [(out.name, out) for _, _, out, _, _ in build_all(jobs)]


def run(group):
    folder, parts = KITS[group]
    more = [data.make] if folder in ("library", "documents") else [scratch] if group in SCRATCH else []

    def measure(o):
        good, rows = entries(folder, o.who), {}

        def row(name, unit):
            return rows.setdefault(name, Row(group, name, unit, *felt(group, name), typical="/" in name and not name.endswith("/mean")))

        for part in parts:
            if len(parts) == 1 or group == "tails" or re.search(o.row, part):
                meters(row, [(who, [out, part, *(f() for f in more)], {}) for who, out in good], 2 if o.quick else o.rounds, agree=group in AGREE)
        return [r for r in rows.values() if re.search(o.row, r.name)]

    return measure


GROUPS = {name: run(name) for name in KITS}
