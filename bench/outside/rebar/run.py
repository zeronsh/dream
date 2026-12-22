import argparse, csv, io, pathlib, re, shutil, subprocess, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, HERE, OUTSIDE, build_all, dream_job, keep

SUITE = OUTSIDE / "src/rebar"
OVERLAY = BUILT / "rebar-benchmarks"
ENGINE = '''
[[engine]]
  name = "dream/pattern"
  cwd = "{cwd}"
  [engine.version]
    bin = "{bin}"
    args = ["--version"]
  [engine.run]
    bin = "{bin}"
'''


def overlay():
    shutil.rmtree(OVERLAY, ignore_errors=True)
    shutil.copytree(SUITE / "benchmarks", OVERLAY, ignore=shutil.ignore_patterns("*.md", "haystacks", "regexes"))
    for shared in ("haystacks", "regexes"):
        (OVERLAY / shared).symlink_to(SUITE / "benchmarks" / shared)
    engines = OVERLAY / "engines.toml"
    text = engines.read_text().replace('"../engines/', f'"{SUITE}/engines/')
    engines.write_text(text + ENGINE.format(cwd=BUILT, bin=BUILT / "rebar-dream"))
    for path in (OVERLAY / "definitions").rglob("*.toml"):
        text = path.read_text().replace("'rust/regex',", "'rust/regex', 'dream/pattern',").replace("|rust/regex.*'", "|rust/regex.*|dream/pattern'")
        path.write_text(text)


def main():
    ask = argparse.ArgumentParser()
    ask.add_argument("filter", nargs="?", default="^curated/")
    ask.add_argument("--engines", default="^(rust/regex|pcre2/jit|re2|hyperscan|dream/pattern)$")
    ask.add_argument("--time", default="1s")
    ask.add_argument("--warmup", default="250ms")
    ask.add_argument("--verify", action="store_true")
    a = ask.parse_args()
    if not build_all([("engine", dream_job(HERE / "rebar/engine.dream", BUILT / "rebar-dream"))]):
        sys.exit(1)
    overlay()
    job = [SUITE / "target/release/rebar", "measure", "-d", OVERLAY, "-f", a.filter, "-e", a.engines, "-i", "--max-time", a.time, "--max-warmup-time", a.warmup]
    if a.verify:
        job.append("--test")
    done = subprocess.run(job, capture_output=True, text=True)
    print(done.stderr[-3000:], file=sys.stderr)
    if a.verify:
        print(done.stdout)
        return
    rows = {}
    for r in csv.DictReader(io.StringIO(done.stdout)):
        rows.setdefault(r["name"], {})[r["engine"]] = r
    keep("rebar", rows)
    for name, found in sorted(rows.items()):
        print(f"{name:55} " + "  ".join(f"{e.split('/')[0]} {'failed' if r['err'] else r['median']}" for e, r in sorted(found.items())))


main()
