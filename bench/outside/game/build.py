import json, pathlib, shutil, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
from common import BUILT, CLANG, GCC, HERE, LIBRARIES, OUTSIDE, TOOLS, build_all, dream_job

SOURCES = OUTSIDE / "bg/src"
FLAGS = "-pipe -O3 -fomit-frame-pointer".split()
MACHINES = {"suite": "ivybridge", "native": "native"}


def source_of(problem, name):
    kind, number = name.split("-")
    folder = SOURCES / problem
    return folder / (f"{problem}.{kind}-{number}.{kind}" if number != "1" else f"{problem}.{kind}")


def binary(problem, name, tag):
    kind, number = name.split("-")
    if kind == "rust":
        return BUILT / f"rust-{'suite' if tag == 'suite' else 'native'}/release/{problem}_rust_{number}"
    return BUILT / "game" / f"{problem}-{name}-{tag}"


def rival_jobs(rivals):
    jobs = []
    for problem, about in rivals.items():
        for name, flags, libraries, _ in about["entries"]:
            kind = name.split("-")[0]
            if kind == "rust":
                continue
            source = BUILT / "game" / f"{problem}-{name}{'.c' if kind == 'gcc' else '.cpp'}"
            shutil.copy(source_of(problem, name), source)
            flags = [f.replace("VCL", str(OUTSIDE / "src/vcl")).replace("KLIB", str(OUTSIDE / "src/klib")) for f in flags.split()]
            for tag, compiler, machine in [
                ("suite", GCC / ("gcc" if kind == "gcc" else "g++"), "ivybridge"),
                ("gcc", GCC / ("gcc" if kind == "gcc" else "g++"), "native"),
                ("clang", CLANG / ("clang" if kind == "gcc" else "clang++"), "native"),
            ]:
                extra = [f"-L{LIBRARIES}"] if tag != "clang" else [f"-L{TOOLS}/llvm/LLVM-23.1.8-Linux-X64/lib/x86_64-unknown-linux-gnu", f"-Wl,-rpath,{TOOLS}/llvm/LLVM-23.1.8-Linux-X64/lib/x86_64-unknown-linux-gnu"]
                exact = ["-ffp-contract=off"] if problem == "mandelbrot" and machine == "native" else []
                jobs.append((f"{problem} {name} {tag}", [compiler, *FLAGS, f"-march={machine}", *flags, *exact, "-w", source, "-o", binary(problem, name, tag), *extra, *libraries.split()]))
    return jobs


def dream_jobs(problems):
    jobs = []
    for problem in problems:
        for source in sorted((HERE / "game").glob(f"{problem}*.dream")):
            for tag, cpu in [("suite", "x86-64-v3"), ("native", "native")]:
                jobs.append((f"{source.stem} {tag}", dream_job(source, BUILT / "game" / f"{source.stem}-dream-{tag}", cpu)))
    return jobs


def main():
    (BUILT / "game").mkdir(parents=True, exist_ok=True)
    rivals = json.loads((HERE / "game/rivals.json").read_text())
    what = sys.argv[1] if len(sys.argv) > 1 else "all"
    rivals = {p: about for p, about in rivals.items() if len(sys.argv) < 3 or p == sys.argv[2]}
    jobs = ([] if what == "dream" else rival_jobs(rivals)) + ([] if what == "rivals" else dream_jobs(rivals))
    good = build_all(jobs)
    print(f"{len(good)} of {len(jobs)} built")


if __name__ == "__main__":
    main()
