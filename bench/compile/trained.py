import argparse
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "0")

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / "target" / "trained"
TRIED = ["bytecode_vm", "crc_table", "flexbox", "lexer", "lz4", "numeric", "path_tracer", "sat", "sorted_search", "spreadsheet"]
KNOWN = 0.6


def rustc(*args):
    return subprocess.run(["rustc", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def build(host, where, flag, *more):
    without_places = [f"--remap-path-prefix={ROOT}=dream", f"--remap-path-prefix={Path.home()}=home"]
    flags = f"target.{host}.rustflags={json.dumps([flag, *more, *without_places])}"
    command = ["cargo", "build", "--release", "-p", "dream", "--bin", "dream", "--target", host, "--config", flags]
    subprocess.run([*command, "--target-dir", str(where)], cwd=ROOT, check=True)
    return where / host / "release" / ("dream.exe" if "windows" in host else "dream")


LEAVE = """
extern int __llvm_profile_dump(void);
int __stdcall __real_TerminateProcess(void *, unsigned);
int __stdcall __wrap_TerminateProcess(void *process, unsigned code) {
  if (process == (void *)-1) __llvm_profile_dump();
  return __real_TerminateProcess(process, code);
}
"""


def runtime_for_windows(sources):
    unit = TARGET / "runtime"
    shutil.rmtree(unit, ignore_errors=True)
    shutil.copytree(sources / "lib" / "profile", unit)
    platform = unit / "InstrProfilingPlatformWindows.c"
    text = platform.read_text()
    for part, name in (("n", "Names"), ("c", "Counters"), ("b", "Bitmap")):
        begin = f'COMPILER_RT_SECTION(".lprf{part}$A") {name}Start'
        text = re.sub(re.escape(begin) + r"[^;]*;", begin + "[16] __attribute__((aligned(16))) = {0};", text)
        text = text.replace(f"&{name}Start + 1", f"{name}Start + 16")
    platform.write_text(text)
    merging = unit / "InstrProfilingFile.c"
    shortens = "  (void)COMPILER_RT_FTRUNCATE(ProfileFile, __llvm_profile_get_size_for_buffer());\n"
    merging.write_text(merging.read_text().replace("  *MergeDone = 1;\n", shortens + "  *MergeDone = 1;\n"))
    mapping = unit / "WindowsMMap.c"
    closes = "    ret = MAP_FAILED;\n  }\n  CloseHandle(h);\n  return ret;"
    mapping.write_text(mapping.read_text().replace("    CloseHandle(h);\n    ret = MAP_FAILED;\n  }\n  return ret;", closes))
    (unit / "InstrLeave.c").write_text(LEAVE)
    files = [f for f in unit.glob("Instr*.c*") if not re.search("Platform(?!Windows)", f.name)] + [unit / "WindowsMMap.c"]
    flags = ["-O2", "-fvisibility=hidden", "-fno-builtin", "-DCOMPILER_RT_HAS_ATOMICS=1", f"-I{sources / 'include'}"]
    subprocess.run(["x86_64-w64-mingw32-gcc", *flags, "-c", *files], cwd=unit, check=True)
    library = unit / "runtime.a"
    subprocess.run(["x86_64-w64-mingw32-ar", "rcs", library, *unit.glob("*.o")], check=True)
    return library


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


def of_small_builds(compiler, profiles):
    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        subprocess.run([compiler, "new", "hello"], cwd=scratch, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        hello = scratch / "hello"
        main = hello / "src" / "main.dream"
        text = main.read_text()
        out = scratch / "out"
        jobs = [(["build", "--debug"], text), (["build", "--debug"], text), (["build", "--debug"], text.replace("Hello", "Hi")), (["build", "--debug"], text + "fn other(x: u64) -> u64 { x / 2 }\n"), (["check"], text), (["check"], text.replace("Hello", "Hi"))]
        jobs += [(["build", mode, "--no-cache", ROOT / "examples" / f"{name}.dream", "-o", out], text) for mode in ("--debug", "--release") for name in TRIED]
        found = []
        for k, (command, now) in enumerate(jobs):
            main.write_text(now)
            where = profiles / f"small{k}"
            env = {**os.environ, "DREAM_WAITS_FOR_STD": "1", "XDG_CACHE_HOME": str(scratch / "cache"), "LLVM_PROFILE_FILE": str(where / "%p.profraw")}
            subprocess.run([compiler, *command], cwd=hello, env=env, check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            found.append(where)
        return found


def executed(profile):
    text = subprocess.run([profdata(), "show", "--all-functions", "--counts", profile], check=True, capture_output=True, text=True).stdout
    return {name.split(";")[-1] for name in re.findall(r"^  (\S+):\n(?:    .*\n)*?    Block counts: \[.*[1-9].*\]$", text, re.M)}


def places(small, everything):
    seen = {}
    for k, where in enumerate(small):
        subprocess.run([profdata(), "merge", "-o", TARGET / f"small{k}.profdata", where], check=True)
        found = executed(TARGET / f"small{k}.profdata")
        if len(found) < (1000 if k == 0 else 1):
            sys.exit(f"the profile of small build {k} names {len(found)} functions that ran: the order of the compiler's functions would be lost")
        for name in found:
            seen[name] = seen.get(name, 0) + 1
    often = sorted(seen, key=lambda name: (-seen[name], name))
    names = [*often, *sorted(executed(everything) - seen.keys())]
    order = TARGET / "order.txt"
    order.write_text("".join(f"{name}\n" for name in names))
    return names, [f"-Clink-arg=-Wl,--symbol-ordering-file={order}", "-Clink-arg=-Wl,--no-warn-symbol-ordering"]


def functions(compiler):
    file = Path(compiler).read_bytes()
    table, size, count = struct.unpack_from("<Q", file, 40)[0], *struct.unpack_from("<HH", file, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", file, table + size * k) for k in range(count)]
    found = {}
    for kind, at, length, link in ((s[1], s[4], s[5], s[6]) for s in sections):
        if kind == 2:
            texts = sections[link][4]
            for name, info, _, _, address, _ in struct.iter_unpack("<IBBHQQ", file[at:at + length]):
                if info & 15 == 2 and address:
                    start = texts + name
                    found[file[start:file.index(b"\0", start)].decode()] = address
    return found


def held(compiler, names):
    found = functions(compiler)
    known = [found[name] for name in names if name in found]
    if len(known) < len(names) * KNOWN:
        sys.exit(f"the finished compiler has {len(known)} of the {len(names)} functions in the order: they are named otherwise there")
    first = list(dict.fromkeys(known))[:1000]
    if first != sorted(set(found.values()))[:len(first)]:
        sys.exit(f"the first {len(first)} functions of the order are not the first ones of the finished compiler")
    print(f"order: {len(known)} of {len(names)} functions, the first {len(first)} lie at the start of the code", file=sys.stderr)


def tried(compiler):
    compiler = Path(compiler).resolve()
    ending = ".exe" if os.name == "nt" else ""

    def says(command, where):
        ran = subprocess.run([str(part) for part in command], cwd=where, capture_output=True, text=True, encoding="utf-8", timeout=600)
        if ran.returncode != 0:
            sys.exit(f"the trained compiler is not right: {' '.join(map(str, command))} ends with {ran.returncode}\n{ran.stdout}{ran.stderr}")
        return ran.stdout

    def is_right(got, wanted, name, mode):
        if got != wanted:
            sys.exit(f"the trained compiler is not right: {name} {mode} says {got!r} instead of {wanted!r}")

    with tempfile.TemporaryDirectory() as scratch:
        scratch = Path(scratch)
        hi = scratch / "hi.dream"
        hi.write_text('fn main() needs Out { Out.println("hi") }\n')
        says([compiler, "new", "hello"], scratch)
        programs = [(hi, "hi\n")] + [(ROOT / "examples" / f"{name}.dream", (ROOT / "examples" / f"{name}.expect").read_text(encoding="utf-8")) for name in TRIED]
        for mode in ("--debug", "--release", "--small"):
            is_right(says([compiler, "run", mode], scratch / "hello"), "Hello, world!\n", "hello", mode)
            for program, wanted in programs:
                out = scratch / (program.stem + mode + ending)
                says([compiler, "build", mode, "--no-cache", program, "-o", out], ROOT)
                is_right(says([out], scratch), wanted, program.stem, mode)
    print(f"tried: hi, hello and {len(TRIED)} examples run as they should in debug, --release and --small", file=sys.stderr)


def this_host():
    return next(line.split()[1] for line in rustc("-vV").splitlines() if line.startswith("host:"))


def profdata():
    merge = os.environ.get("LLVM_PROFDATA") or Path(rustc("--print", "sysroot")) / "lib" / "rustlib" / this_host() / "bin" / "llvm-profdata"
    if not Path(merge).exists():
        sys.exit("the toolchain has no llvm-profdata: rustup component add llvm-tools, or name one in LLVM_PROFDATA")
    return merge


def merged(*profiles):
    subprocess.run([profdata(), "merge", "-o", TARGET / "all.profdata", *profiles], check=True)
    return TARGET / "all.profdata"


def for_windows(sources):
    libraries = ["-Wl,--wrap=TerminateProcess", runtime_for_windows(sources), "-lmingwex", "-lmsvcrt", "-lkernel32", "-lmingwex", "-lgcc", "-lmsvcrt"]
    os.environ["RUSTC_BOOTSTRAP"] = "1"
    return ["-Zno-profiler-runtime", f"-Clink-args={' '.join(map(str, libraries))}"]


def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_subparsers(dest="mode")
    measuring = modes.add_parser("measure", help="only the compiler that counts, for a Windows machine")
    measuring.add_argument("sources", type=Path, help="compiler-rt of the LLVM that rustc has")
    training = modes.add_parser("train", help="on that machine: run it")
    training.add_argument("compiler", type=Path)
    training.add_argument("profiles", type=Path)
    using = modes.add_parser("use", help="the compiler for Windows from the profiles that came back")
    using.add_argument("profiles", type=Path)
    trying = modes.add_parser("try", help="whether a trained compiler makes programs that run, on the machine it is for")
    trying.add_argument("compiler", type=Path)
    a = parser.parse_args()
    if a.mode == "try":
        return tried(a.compiler)
    if a.mode == "train":
        a.profiles.mkdir(parents=True, exist_ok=True)
        return train(a.compiler.resolve(), a.profiles.resolve())
    host = this_host()
    windows = "x86_64-pc-windows-gnu"
    if a.mode == "measure":
        return print(build(windows, TARGET / "measured", "-Cprofile-generate=profiles", *for_windows(a.sources.resolve())))
    if a.mode == "use":
        return print(build(windows, TARGET, f"-Cprofile-use={merged(a.profiles)}"))
    profiles = TARGET / "profiles"
    shutil.rmtree(profiles, ignore_errors=True)
    profiles.mkdir(parents=True)
    measuring = build(host, TARGET / "measured", f"-Cprofile-generate={profiles}")
    train(measuring, profiles)
    shutil.rmtree(TARGET / "small", ignore_errors=True)
    small = of_small_builds(measuring, TARGET / "small")
    everything = merged(profiles, *small)
    names, order = places(small, everything) if host == "x86_64-unknown-linux-gnu" else ([], [])
    compiler = build(host, TARGET, f"-Cprofile-use={everything}", *order)
    if names:
        held(compiler, names)
    tried(compiler)
    print(compiler)


if __name__ == "__main__":
    main()
