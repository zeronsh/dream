import argparse, json, pathlib, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, HERE, OUTSIDE, build_all, dream_job, keep, shell

TASKS = ["partial_tweets", "distinct_user_id", "find_tweet", "top_tweet", "kostya", "large_random"]
WHOLE = ["twitter.json", "canada.json", "citm_catalog.json", "gsoc-2018.json"]
DATA = OUTSIDE / "data/json"
TREE = OUTSIDE / "src/simdjson"
VALID = OUTSIDE / "src/jsontestsuite/test_parsing"


def rivals(tag):
    program = BUILT / f"simdjson-{tag}/benchmark/bench_ondemand"
    ok, text = shell([program, f"--benchmark_filter=^({'|'.join(TASKS)})<", "--benchmark_min_time=0.2s", "--benchmark_repetitions=1", "--benchmark_format=json"], cwd=TREE)
    if not ok:
        sys.exit(text[-800:])
    for b in json.loads(text[text.index("{"):text.rindex("}") + 1])["benchmarks"]:
        task, by = b["name"].split("/")[0].rstrip(">").split("<", 1)
        if b.get("error_occurred"):
            print(f"{b['name']}: {b.get('error_message')}")
            continue
        yield task, by, b["best_bytes_per_sec"] / 1e9, b["bytes_per_second"] / 1e9


def dream(tag, files):
    ok, text = shell([BUILT / f"json-tasks-{tag}", DATA, *files])
    if not ok:
        sys.exit(text[-800:])
    for line in text.splitlines():
        if not line.startswith("values:"):
            name, least, middle, speed, _ = line.split()
            yield name, "dream", float(speed), float(speed) * int(least) / int(middle)


def check():
    wrong = 0
    files = sorted(VALID.glob("*.json"))
    for f in files:
        ok, text = shell([BUILT / "json-accepts-native", f])
        said = text.split()[:1] or ["crashed"]
        kind = f.name[0]
        if said[0] not in ("yes", "no") or kind == "y" and said[0] != "yes" or kind == "n" and said[0] != "no":
            wrong += 1
            print(f"{f.name}: {text.strip()[:200]}")
    print(f"{len(files)} files of JSONTestSuite, {wrong} judged wrongly")


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--build", action="store_true")
    p.add_argument("--check", action="store_true")
    p.add_argument("--whole", action="store_true")
    p.add_argument("--rounds", type=int, default=3)
    p.add_argument("--tags", default="suite,native")
    o = p.parse_args()
    if o.build:
        jobs = [(f"{s} {t}", dream_job(HERE / f"json/{s}.dream", BUILT / f"json-{s}-{t}", c)) for s in ("tasks", "accepts") for t, c in (("suite", "x86-64-v3"), ("native", "native"))]
        if len(build_all(jobs)) != len(jobs):
            sys.exit(1)
    if o.check:
        return check()
    best = {}
    for tag in o.tags.split(","):
        for r in range(o.rounds):
            for source in ([dream, rivals], [rivals, dream])[r % 2]:
                for task, by, top, usual in source(tag, WHOLE if o.whole else []) if source is dream else source(tag):
                    row = best.setdefault(task, {}).setdefault(f"{by} {tag}", [0, 0])
                    row[0], row[1] = max(row[0], top), max(row[1], usual)
    keep("json", best)
    for task, row in best.items():
        for by, (top, usual) in sorted(row.items(), key=lambda x: -x[1][0]):
            print(f"{task:24}{by:44}{top:8.3f}{usual:8.3f} GB/s")


main()
