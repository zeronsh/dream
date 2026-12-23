import argparse, json, pathlib, re, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from build import binary, dream_jobs, source_of
from common import BUILT, HERE, OUTSIDE, Entry, build_all, keep, once, race

DATA = OUTSIDE / "data"
EXPECT = OUTSIDE / "bg/expect"
LANGUAGES = {"gcc": "C", "gpp": "C++", "rust": "Rust"}


def input_of(size):
    path = DATA / f"fasta-{size}.txt"
    if not path.exists():
        DATA.mkdir(parents=True, exist_ok=True)
        maker = Entry("fasta", "C", [binary("fasta", "gcc-7", "gcc"), size])
        once(maker, out=path)
    return path


def entries_of(problem, about, small, tags):
    argument = about["small"] if small and "small" in about else about["argument"]
    stdin = "/dev/null"
    if "input" in about:
        stdin = EXPECT / f"{problem}-input.txt" if small else input_of(about["input"])
    out = []
    for source in sorted((HERE / "game").glob(f"{problem}*.dream")):
        for tag in tags:
            path = BUILT / "game" / f"{source.stem}-dream-{'suite' if tag == 'suite' else 'native'}"
            if path.exists() and not any(e.command[0] == str(path) for e in out):
                out.append(Entry(source.stem.replace(problem, "dream"), "Dream", [path, argument], source, stdin, "suite" if tag == "suite" else "native"))
    for name, _, _, by_hand in about["entries"]:
        kind = name.split("-")[0]
        for tag in tags:
            path = binary(problem, name, tag)
            if kind == "rust" and tag == "clang" or not path.exists():
                continue
            out.append(Entry(name + ("*" if by_hand else ""), LANGUAGES[kind], [path, argument], source_of(problem, name), stdin, "native" if kind == "rust" and tag == "gcc" else tag))
    return out


def same(problem, a, b):
    if problem == "nbody":
        return len(a.split()) == len(b.split()) and all(abs(float(x) - float(y)) < 1e-8 for x, y in zip(a.split(), b.split()))
    return a == b


def main():
    p = argparse.ArgumentParser()
    p.add_argument("pattern", nargs="?", default="")
    p.add_argument("--rounds", type=int, default=5)
    p.add_argument("--budget", type=float, default=50)
    p.add_argument("--check", action="store_true")
    p.add_argument("--tags", default="suite,gcc,clang")
    p.add_argument("--only", default="")
    o = p.parse_args()
    rivals = json.loads((HERE / "game/rivals.json").read_text())
    chosen = [x for x in rivals if re.search(o.pattern, x)]
    jobs = dream_jobs(chosen)
    if len(build_all(jobs)) != len(jobs):
        sys.exit(1)
    for problem in chosen:
        entries = [e for e in entries_of(problem, rivals[problem], o.check, o.tags.split(",")) if re.search(o.only, e.name)]
        if o.check:
            wanted = (EXPECT / f"{problem}-output.txt").read_bytes()
            for e in entries:
                status, *_ = once(e, out="/dev/shm/game.out")
                good = status == 0 and same(problem, pathlib.Path("/dev/shm/game.out").read_bytes(), wanted)
                if not good:
                    print(f"{problem} {e.name} {e.tag}: wrong output (status {status})")
            print(f"{problem}: {len(entries)} looked at")
            continue
        race(entries, o.rounds, o.budget)
        rows = sorted((e.row() for e in entries), key=lambda r: r["min"])
        if not o.only:
            keep("game", {problem: rows})
        print(f"\n{problem:<22}{'':8}{'min s':>8}{'median':>8}{'cpu s':>8}{'MB':>8}{'kB':>8}{'lines':>6}")
        for r in rows:
            print(f"{r['name']:<22}{r['tag']:<8}{r['min']:>8.3f}{r['median']:>8.3f}{r['cpu']:>8.3f}{r['peak']:>8.1f}{r['size']:>8.0f}{r['lines']:>6}{'  WRONG' if r['wrong'] else ''}", flush=True)


if __name__ == "__main__":
    main()
