import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM", str(ROOT / "target/release/dream"))
FILE = "dream.proofs"
WIDTHS = ["x86_64-linux", "wasm32-wasi"]


def check(folder, *more):
    said = subprocess.run([DREAM, "check", str(folder.relative_to(ROOT)), "--release", "--no-cache", *more], cwd=ROOT, capture_output=True, text=True)
    return said.returncode == 0, said.stderr


def prepare_std():
    with tempfile.TemporaryDirectory() as place:
        program = Path(place) / "empty.dream"
        program.write_text("fn main() {}\n")
        for width in WIDTHS:
            subprocess.run([DREAM, "check", "--no-cache", f"--target={width}", str(program)], env={**os.environ, "DREAM_WAITS_FOR_STD": "1"}, check=True, capture_output=True)


def refresh(folder):
    file = folder / FILE
    before = file.read_text() if file.is_file() else ""
    file.unlink(missing_ok=True)
    good, said = check(folder, f"--target={WIDTHS[0]}")
    if not good:
        file.write_text(before) if before else None
        return f"FAILED {folder.name}: {said[-600:]}", False
    check(folder, f"--target={WIDTHS[1]}")
    now = file.read_text() if file.is_file() else ""
    return f"{folder.name}: {len(before.splitlines())} records, now {len(now.splitlines())} with {len(now)} bytes{'' if now != before else ', the same'}", True


def main():
    packages = sorted(p.parent for p in (ROOT / "packages").glob("*/dream.toml"))
    folders = [p for p in packages if not sys.argv[1:] or p.name in sys.argv[1:]]
    prepare_std()
    with ThreadPoolExecutor(4) as pool:
        done = list(pool.map(refresh, folders))
    print("\n".join(d[0] for d in done))
    sys.exit(not all(d[1] for d in done))


main()
