import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / "target" / "trained"


def rustc(*args):
    return subprocess.run(["rustc", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def build(host, where, flag):
    without_places = [f"--remap-path-prefix={ROOT}=dream", f"--remap-path-prefix={Path.home()}=home"]
    flags = f"target.{host}.rustflags={json.dumps([flag, *without_places])}"
    command = ["cargo", "build", "--release", "-p", "dream", "--bin", "dream", "--target", host, "--config", flags]
    subprocess.run([*command, "--target-dir", str(where)], cwd=ROOT, check=True)
    return where / host / "release" / "dream"


def train(compiler, profiles):
    programs = [*ROOT.glob("tests/run/*.dream"), *ROOT.glob("bench/programs/*.dream"), *ROOT.glob("examples/*/main.dream")]
    env = {**os.environ, "DREAM_WAITS_FOR_STD": "1", "LLVM_PROFILE_FILE": str(profiles / "%m.profraw")}
    with tempfile.TemporaryDirectory() as scratch:
        first = Path(scratch) / "first.dream"
        first.write_text("fn main() {}\n")
        out = str(Path(scratch) / "first")
        subprocess.run([compiler, "build", "--no-cache", first, "-o", out], env=env, check=True)

        def compile_both_ways(job):
            k, program = job
            for flags in (["-j1"], ["-j2", "-O"]):
                command = [compiler, "build", *flags, "--no-cache", program, "-o", str(Path(scratch) / str(k))]
                subprocess.run(command, env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=600)

        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(compile_both_ways, enumerate(sorted(programs))))


def main():
    host = next(line.split()[1] for line in rustc("-vV").splitlines() if line.startswith("host:"))
    merge = Path(rustc("--print", "sysroot")) / "lib" / "rustlib" / host / "bin" / "llvm-profdata"
    if not merge.exists():
        sys.exit("the toolchain has no llvm-profdata: rustup component add llvm-tools")
    profiles = TARGET / "profiles"
    shutil.rmtree(profiles, ignore_errors=True)
    profiles.mkdir(parents=True)
    train(build(host, TARGET / "measured", f"-Cprofile-generate={profiles}"), profiles)
    merged = TARGET / "all.profdata"
    subprocess.run([merge, "merge", "-o", merged, profiles], check=True)
    print(build(host, TARGET, f"-Cprofile-use={merged}"))


main()
