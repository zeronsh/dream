import argparse, pathlib, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, HERE, LIBRARIES, OUTSIDE, build_all, dream_job, keep, shell

DATA = OUTSIDE / "data/silesia"
KINDS = {"gzip 6": ("z6.gz", ["zlib,6", "zlib-ng,6", "libdeflate,6"]), "gzip 1": ("z1.gz", ["zlib,1", "libdeflate,1"]), "zstd 3": ("s3.zst", ["zstd,3"]), "zstd 19": ("s19.zst", ["zstd,19"])}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("only", nargs="?", default="")
    p.add_argument("--build", action="store_true")
    p.add_argument("--rounds", type=int, default=5)
    o = p.parse_args()
    if o.build:
        jobs = [(t, dream_job(HERE / "lz/unpack.dream", BUILT / f"lz-unpack-{t}", c)) for t, c in (("suite", "x86-64-v3"), ("native", "native"))]
        if len(build_all(jobs)) != 2:
            sys.exit(1)
    for kind, (packed, names) in KINDS.items():
        if o.only not in kind:
            continue
        rows = {}
        for tag in ("suite", "native"):
            ok, text = shell([BUILT / f"lz-unpack-{tag}", o.rounds, DATA / "silesia.tar", DATA / packed])
            if not ok:
                sys.exit(text)
            rows[f"dream {tag}"] = float(text.split()[1])
            ok, text = shell([BUILT / f"lzbench-{tag}/lzbench", "-qq", "-o4", "-t0,0", f"-i1,{o.rounds}", "-e" + "/".join(names), DATA / "silesia.tar"], env={"LD_LIBRARY_PATH": LIBRARIES})
            for line in text.splitlines():
                cells = line.split(",")
                if len(cells) > 4 and cells[1].replace(".", "").isdigit():
                    rows[f"{cells[0]} {tag}"] = float(cells[2])
        keep("lz", {kind: rows})
        for by, speed in sorted(rows.items(), key=lambda x: -x[1]):
            print(f"{kind:10}{by:32}{speed:9.1f} MB/s")


main()
