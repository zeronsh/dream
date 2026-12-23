import pathlib, re, shutil, subprocess, time

import large
from build import DREAM, ENV, GCC, LLVM
from measure import Row
from setup import PLACE, TOOLS

FOLDER = PLACE / "large"
GROUPS = 25
HOME = {"HOME": str(PLACE / "home")}
MADE = {"dream": [".dream", "main"], "rust": ["target"], "zig": [".zig-cache", "main", "main.o"], "odin": ["main"], "blood": [".blood", "main", "db"], "clang": [], "gcc": []}


def commands(who, mode):
    if who == "dream":
        return [DREAM, "check", "main.dream"] if mode == "check" else [DREAM, "build", *(["--release", "--cpu=native"] if mode == "release" else []), "main.dream", "-o", "main"]
    if who == "rust":
        return ["cargo", "check" if mode == "check" else "build", "--quiet", "--offline", *(["--release"] if mode == "release" else [])]
    if who == "zig":
        how = ["-fno-emit-bin"] if mode == "check" else ["-femit-bin=main", *(["-OReleaseFast", "-mcpu=native"] if mode == "release" else ["-ODebug"])]
        return [TOOLS / "zig/zig", "build-exe", "main.zig", "--cache-dir", ".zig-cache", *how]
    if who == "odin":
        return [TOOLS / "odin/odin", "check", "."] if mode == "check" else [TOOLS / "odin/odin", "build", ".", "-out:main", *(["-o:speed", "-microarch:native"] if mode == "release" else ["-debug"])]
    if who == "blood":
        return [TOOLS / "blood/blood", "check"] if mode == "check" else [TOOLS / "blood/blood", "build", *(["--release", "--opt=3"] if mode == "release" else ["--dev"]), "-o", "main"]
    how = "-O3 -march=native" if mode == "release" else "-O0 -g"
    return ["make", "-s", "-j8", f"CC={(LLVM if who == 'clang' else GCC) / who}", f"FLAGS={how}", *(["check"] if mode == "check" else [])]


def clean(folder, who):
    for name in MADE[who]:
        path = folder / name
        shutil.rmtree(path) if path.is_dir() else path.unlink(missing_ok=True)
    for path in folder.glob("*.o"):
        path.unlink()


def spent(folder, who, mode):
    env = {**ENV, **(HOME if who == "blood" else {}), "CARGO_INCREMENTAL": "0" if mode == "release" else "1"}
    from_ = time.monotonic()
    done = subprocess.run([str(x) for x in commands(who, mode)], cwd=folder, env=env, capture_output=True, text=True, timeout=200)
    took = (time.monotonic() - from_) * 1000
    if done.returncode:
        raise RuntimeError(f"{who} {mode}: {(done.stdout + done.stderr)[:600]}")
    return took


def edit(folder, who, number):
    path = next(folder.rglob(f"part12.{large.ENDING.get(who, 'c')}"))
    path.write_text(re.sub(r"(edited.*?seed [~^] )\d+", lambda m: f"{m[1]}{number}", path.read_text(), flags=re.S))


def answer(folder, who, mode):
    program = folder / ("target/release/large" if mode == "release" else "target/debug/large") if who == "rust" else folder / "main"
    return subprocess.run([program], capture_output=True, text=True, env=ENV).stdout.strip()


def run(o):
    lines, rows = large.write(FOLDER, GROUPS), {}
    folders = {"clang": FOLDER / "c", "gcc": FOLDER / "c", "rust": FOLDER / "rust", **{w: FOLDER / w for w in ("dream", "zig", "odin", "blood")}}

    def add(name, who, value, felt, touch):
        rows.setdefault(name, Row("build", name, "ms", felt, touch)).add(who, value)

    agreed = {}
    slow = set()
    for r in range(1 if o.quick else min(o.rounds, 3)):
        for who in o.who:
            folder, number = folders[who], 1000 * (r + 1)
            try:
                for mode, felt in ("check", 4), ("debug", 4), ("release", 3):
                    if (who, mode) in slow:
                        continue
                    clean(folder, who)
                    add(f"clean_{mode}", who, spent(folder, who, mode), felt, 4)
                    for _ in range(3):
                        number += 1
                        edit(folder, who, number)
                        took = spent(folder, who, mode)
                        add(f"edit_{mode}", who, took, 5 if mode != "release" else 3, 5)
                        if took > 5000:
                            slow.add((who, mode))
                            break
                    if mode != "check":
                        said = answer(folder, who, mode)
                        if took <= 5000 and agreed.setdefault((r, mode), said) != said:
                            print(f"{who} {mode}: {said} is not {agreed[r, mode]}")
            except RuntimeError as e:
                print(e)
                continue
    print(f"build: {lines} lines of Dream in {GROUPS + 1} files")
    return list(rows.values())
