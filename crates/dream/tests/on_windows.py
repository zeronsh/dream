import argparse
import concurrent.futures
import ctypes
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import zipfile
from pathlib import Path, PureWindowsPath

ROOT = Path(__file__).resolve().parents[3]
TARGET = "x86_64-pc-windows-gnu"
MADE_UP_PROGRAMS_FOR_CARDS = {"crates/dream/card", "crates/dream/screens", "crates/gpu/cases", "crates/gpu/fuzz"}
WRAPPER = """#!{python}
import os, sys
ROOT, AT = {root!r}, {at!r}
for name, value in list(os.environ.items()):
    if name in ("CARGO_MANIFEST_DIR", "CARGO_TARGET_TMPDIR") or name.startswith("CARGO_BIN_EXE_"):
        inside = os.path.relpath(value, ROOT) if name == "CARGO_MANIFEST_DIR" else "target/tmp" if name == "CARGO_TARGET_TMPDIR" else "target/fastrel/" + os.path.basename(value)
        os.environ[name] = AT + "\\\\" + inside.replace("/", "\\\\")
os.execvp(sys.argv[1], sys.argv[1:])
"""


def pack(at, out):
    build = ROOT / "target" / "on-windows"
    build.mkdir(parents=True, exist_ok=True)
    wrapper = build / "rustc"
    text = WRAPPER.format(python=sys.executable, root=str(ROOT), at=str(PureWindowsPath(at)))
    if not wrapper.exists() or wrapper.read_text() != text:
        wrapper.write_text(text)
        wrapper.chmod(0o755)
    command = ["cargo", "test", "--no-run", "--profile", "fastrel", "--workspace", "--lib", "--bins", "--tests", "--target", TARGET, "--target-dir", str(build), "--message-format=json-render-diagnostics"]
    built = subprocess.run(command, cwd=ROOT, env={**os.environ, "RUSTC_WRAPPER": str(wrapper)}, stdout=subprocess.PIPE, text=True)
    if built.returncode != 0:
        sys.exit("the tests do not build for Windows")
    made = [m for m in map(json.loads, built.stdout.splitlines()) if m.get("executable")]
    listing, files, links = [], {}, {}
    for m in made:
        crate = Path(m["manifest_path"]).parent.relative_to(ROOT).as_posix()
        kind, name, file = m["target"]["kind"][0], m["target"]["name"], Path(m["executable"])
        if f"{crate}/{name}" in MADE_UP_PROGRAMS_FOR_CARDS:
            continue
        if m["profile"]["test"]:
            files[f"target/fastrel/deps/{file.name}"] = file
            listing.append({"crate": crate, "name": name, "kind": kind, "file": f"target/fastrel/deps/{file.name}"})
        else:
            files[f"target/fastrel/{file.name}"] = file
    listing.sort(key=lambda t: (t["crate"], t["kind"], t["name"]))
    commit = subprocess.run(["git", "describe", "--always", "--dirty", "--abbrev=12"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.strip()
    tracked = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split("\0")
    for name in filter(None, tracked):
        if (ROOT / name).is_symlink() and (ROOT / name).is_dir():
            links[name] = os.readlink(ROOT / name)
            continue
        inside = [ROOT / name] if (ROOT / name).is_file() else [p for p in (ROOT / name).rglob("*") if p.is_file()]
        files.update({p.relative_to(ROOT).as_posix(): p for p in inside})
    unfinished = Path(f"{out}.part")
    with zipfile.ZipFile(unfinished, "w", zipfile.ZIP_DEFLATED, compresslevel=3) as archive:
        archive.writestr("tests-on-windows.json", json.dumps({"commit": commit, "tests": listing}))
        for name, text in links.items():
            archive.writestr(name, text)
        for name, file in sorted(files.items()):
            if name.endswith(".exe") and name.startswith("target/"):
                small = Path(tempfile.gettempdir()) / f"on-windows-{os.getpid()}.exe"
                subprocess.run(["x86_64-w64-mingw32-strip", "--strip-all", "-o", small, file], check=True)
                archive.write(small, name)
                small.unlink()
            else:
                archive.write(file, name)
    unfinished.replace(out)
    print(f"{out}: {commit}, {len(listing)} programs of tests, {Path(out).stat().st_size >> 20} MB")


def keep_to_itself(cores):
    kernel = ctypes.WinDLL("kernel32", use_last_error=True)
    for f in (kernel.GetCurrentProcess, kernel.CreateJobObjectW):
        f.restype = ctypes.c_void_p
    me = ctypes.c_void_p(kernel.GetCurrentProcess())
    below_normal, no_dialogs, ends_with_its_handle, limits = 0x4000, 0x8003, 0x2000, 9
    kernel.SetErrorMode(no_dialogs)
    kernel.SetPriorityClass(me, below_normal)
    kernel.SetProcessAffinityMask(me, ctypes.c_size_t((1 << cores) - 1))
    job = ctypes.c_void_p(kernel.CreateJobObjectW(None, None))
    words = (ctypes.c_uint64 * 18)()
    words[2] = ends_with_its_handle
    if not kernel.SetInformationJobObject(job, limits, words, ctypes.sizeof(words)) or not kernel.AssignProcessToJobObject(job, me):
        sys.exit(f"no job for the tests: {ctypes.get_last_error()}")


LONGEST_FIRST = ["crates/dream/edits", "crates/dream/programs", "crates/dream/promises", "crates/dream/mistakes", "crates/dream/packages", "crates/prove/dream_prove", "crates/dream/dreamfront", "crates/dream/small", "crates/sema/dream_sema", "crates/dream/spineless", "crates/dream/trusted", "crates/dream/debugging", "crates/dream/apps"]
GENERATORS = {"called_with": 1200, "closures": 700, "errors": 1500, "once": 1000, "texts": 1500}
NEEDS_NODE = {"crates/dream/waiting", "crates/dream/wasm", "crates/dream/web", "crates/wasm/fuzz", "crates/wasm/modules", "crates/wasm/relaxed"}


def written(tree, test):
    folder = tree / test["crate"]
    places = [folder / "tests" / f"{test['name']}.rs", *(folder / "tests" / test["name"]).glob("**/*.rs")] if test["kind"] == "test" else [*folder.glob("src/**/*.rs")]
    names = set()
    for text in (p.read_text("utf-8") for p in places if p.exists()):
        names.update(re.findall(r"#\[test\]\s*(?:#\[[^\n]*\]\s*)*fn (\w+)", text))
    return names


def run_one(tree, test, threads, limit, more, environment, out):
    program = tree / test["file"]
    start = time.time()
    options = {"cwd": tree / test["crate"], "env": environment, "stdin": subprocess.DEVNULL, "stdout": subprocess.PIPE, "stderr": subprocess.STDOUT, "creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0)}
    listed = subprocess.run([program, "--list"], **options).stdout.decode("utf-8", "replace")
    known = [l[: -len(": test")] for l in listed.splitlines() if l.endswith(": test")]
    child = subprocess.Popen([program, f"--test-threads={threads}", *more], **options)
    timer = threading.Timer(limit, lambda: subprocess.run(["taskkill", "/T", "/F", "/PID", str(child.pid)], capture_output=True))
    timer.start()
    said = child.communicate()[0].decode("utf-8", "replace").replace("\r\n", "\n")
    is_late = not timer.is_alive()
    timer.cancel()
    (out / f"{test['crate'].replace('/', '-')}-{test['name']}-{test['kind']}.txt").write_text(said, "utf-8")
    verdicts = dict(re.findall(r"^test (\S+)(?: - should panic)? \.\.\. (?:[^\n]*\n(?!test ))*?.*?\b(ok|FAILED|ignored)\b", said, re.M))
    of = lambda verdict: [n for n in known if verdicts.get(n) == verdict]
    is_whole = re.search(r"^test result: ", said, re.M) is not None
    return {
        **test,
        "seconds": round(time.time() - start, 1),
        "passed": of("ok"),
        "failed": of("FAILED"),
        "ignored": of("ignored"),
        "without_an_answer": [] if is_whole else [n for n in known if n not in verdicts],
        "ended": "too late" if is_late else child.returncode,
        "skipped": re.findall(r"^SKIPPED: (.*)$", said, re.M),
        "known": sorted({n.rsplit("::", 1)[-1] for n in known}),
    }


def generate(tree, name, first, cores, environment, out):
    keep = out / "kept" / name
    shutil.rmtree(keep, ignore_errors=True)
    keep.mkdir(parents=True)
    own = {"DREAM": str(tree / "target" / "fastrel" / "dream.exe"), "DREAM_FUZZ_KEEP": str(keep), "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    command = [sys.executable, tree / "crates" / "dreamfuzz" / f"{name}.py", str(first), str(GENERATORS[name]), str(cores)]
    start = time.time()
    done = subprocess.run(command, cwd=keep, env={**environment, **own}, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    said = done.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
    (out / f"generator-{name}.txt").write_text(said, "utf-8")
    print(f"{'ok  ' if done.returncode == 0 else 'FAIL'} {time.time() - start:7.1f} s {GENERATORS[name]} programs from {first}  generator/{name}", flush=True)
    return done.returncode == 0


def run(tree, only, cores, at_once, limit, out, with_screen, first_seed, more):
    if os.name == "nt":
        keep_to_itself(cores)
    listing = json.loads((tree / "tests-on-windows.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    scratch = tree / "target" / "tmp"
    for own in ("temporary", "local"):
        (scratch / own).mkdir(parents=True, exist_ok=True)
    environment = {**os.environ, "DREAM_WAITS_FOR_STD": "1", "RUST_TEST_THREADS": str(cores), "TMP": str(scratch / "temporary"), "TEMP": str(scratch / "temporary"), "LOCALAPPDATA": str(scratch / "local")}
    tools = Path(os.environ.get("ProgramFiles", "")) / "Git" / "usr" / "bin"
    if not with_screen:
        environment["DREAM_WITHOUT_A_SCREEN"] = "1"
    if tools.exists():
        environment["PATH"] = f"{os.environ['PATH']}{os.pathsep}{tools}"
    def with_what_is_absent(tests):
        for r in tests:
            beside = [o["known"] for o in tests if o["crate"] == r["crate"] and "test" not in (o["kind"], r["kind"])]
            r["absent"] = sorted(written(tree, r) - set(r["known"]).union(*beside))
            yield {k: v for k, v in r.items() if k != "known"}

    chosen = [t for t in listing["tests"] if not only or any(o in f"{t['crate']}/{t['name']}/{t['kind']}" for o in only)]
    results, start = [], time.time()
    left_out = [] if shutil.which("node") else sorted({f"{t['crate']}/{t['name']}" for t in chosen} & NEEDS_NODE)
    chosen = [t for t in chosen if f"{t['crate']}/{t['name']}" not in left_out]
    first = {name: i for i, name in enumerate(LONGEST_FIRST)}
    chosen.sort(key=lambda t: (first.get(f"{t['crate']}/{t['name']}", len(first)), t["crate"] != "crates/dream"))
    beside_each_other = concurrent.futures.ThreadPoolExecutor(at_once)
    for r in (f.result() for f in concurrent.futures.as_completed([beside_each_other.submit(run_one, tree, test, cores, limit, more, environment, out) for test in chosen])):
        results.append(r)
        bad = r["failed"] + r["without_an_answer"]
        is_right = not bad and r["ended"] == 0
        if not is_right or r["known"]:
            print(f"{'ok  ' if is_right else 'FAIL'} {r['seconds']:7.1f} s {len(r['passed']):4} passed {len(bad):3} failed {len(r['skipped']):3} skipped {len(r['ignored']):3} ignored  {r['crate']}/{r['name']}" + ("" if is_right else f"  (ended with {r['ended']}): {' '.join(bad)}"), flush=True)
    generators = [g for g in GENERATORS if not only or any(o in f"generator/{g}" for o in only)]
    are_wrong = [g for g in generators if not generate(tree, g, first_seed, cores, environment, out)]
    results = sorted(with_what_is_absent(results), key=lambda r: (r["crate"], r["kind"], r["name"]))
    (out / "results.json").write_text(json.dumps({"commit": listing["commit"], "results": results}, indent=1))
    for r in results:
        for what in r["skipped"]:
            print(f"skipped     {r['crate']}/{r['name']}: {what[:300]}")
    for r in results:
        if r["absent"]:
            print(f"not built   {r['crate']}/{r['name']}: {len(r['absent'])}: {' '.join(r['absent'])[:300]}")
    print(f"left out    {' '.join(sorted(MADE_UP_PROGRAMS_FOR_CARDS))}: random programs reset the driver of a real card")
    for name in left_out:
        print(f"left out    {name}: this system has no node, which runs programs for WebAssembly")
    count = lambda key: sum(len(r[key]) for r in results)
    wrong = [r for r in results if r["failed"] or r["without_an_answer"] or r["ended"] != 0]
    print(f"{listing['commit']}: {count('passed')} passed, {count('failed') + count('without_an_answer')} failed, {count('skipped')} skipped, {count('ignored')} ignored, {count('absent')} not built for Windows, {len(left_out)} programs of tests left out, {len(generators) - len(are_wrong)} of {len(generators)} generators right, {round(time.time() - start)} s")
    sys.exit(1 if wrong or are_wrong else 0)


def main():
    parser = argparse.ArgumentParser()
    modes = parser.add_subparsers(dest="mode", required=True)
    packing = modes.add_parser("pack")
    packing.add_argument("at", help="the folder on Windows where the archive will be unpacked")
    packing.add_argument("out", type=Path)
    running = modes.add_parser("run")
    running.add_argument("tree", type=Path)
    running.add_argument("--only", action="append", default=[])
    running.add_argument("--cores", type=int, default=8)
    running.add_argument("--at-once", type=int, default=3, help="programs of tests that run beside each other")
    running.add_argument("--limit", type=float, default=1800, help="seconds for one of them")
    running.add_argument("--out", type=Path)
    running.add_argument("--with-screen", action="store_true", help="also what opens windows and uses the graphics card")
    running.add_argument("--first-seed", type=int, default=int(time.time()) // 86400 * 10000, help="of the programs that generators write, another one each day")
    running.add_argument("more", nargs="*")
    a = parser.parse_args()
    if a.mode == "pack":
        pack(a.at, a.out)
    else:
        run(a.tree.resolve(), a.only, a.cores, a.at_once, a.limit, a.out or a.tree.resolve() / "target" / "said", a.with_screen, a.first_seed, a.more)


main()
