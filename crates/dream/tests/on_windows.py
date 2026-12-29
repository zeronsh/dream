import argparse
import concurrent.futures
import ctypes
import itertools
import json
import os
import re
import shutil
import signal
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
    no_dialogs, ends_with_its_handle, limits = 0x8003, 0x2000, 9
    kernel.SetErrorMode(no_dialogs)
    kernel.SetProcessAffinityMask(me, ctypes.c_size_t((1 << cores) - 1))
    job = ctypes.c_void_p(kernel.CreateJobObjectW(None, None))
    words = (ctypes.c_uint64 * 18)()
    words[2] = ends_with_its_handle
    if not kernel.SetInformationJobObject(job, limits, words, ctypes.sizeof(words)) or not kernel.AssignProcessToJobObject(job, me):
        sys.exit(f"no job for the tests: {ctypes.get_last_error()}")


class Known(ctypes.Structure):
    _fields_ = [("next", ctypes.c_uint32), ("threads", ctypes.c_uint32), ("own", ctypes.c_int64), ("faults", ctypes.c_uint32 * 2), ("cycles", ctypes.c_uint64), ("began", ctypes.c_int64), ("worked", ctypes.c_int64 * 2), ("letters", ctypes.c_uint16 * 2), ("name", ctypes.c_void_p), ("priority", ctypes.c_int32), ("pid", ctypes.c_size_t), ("parent", ctypes.c_size_t), ("handles", ctypes.c_uint32 * 2), ("sizes", ctypes.c_size_t * 12), ("committed", ctypes.c_size_t)]


class Memory(ctypes.Structure):
    _fields_ = [("size", ctypes.c_uint32), ("load", ctypes.c_uint32)] + [(name, ctypes.c_uint64) for name in ("all", "memory", "limit", "commit", "addresses", "free_addresses", "more")]


class Room:
    PAUSES, GOES_ON, MEMORY, WORTH_IT, EVERY, REPEATS = 1024, 2048, 2048, 200, 0.1, float("inf")

    def __init__(self, folder, out, least):
        self.folder, self.least = folder, least
        self.is_low, self.ends, self.lowest, self.waited = False, 0, None, 0.0
        self.programs, self.lock, self.goes_on = {}, threading.Lock(), threading.Event()
        self.goes_on.set()
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
        self.answer, self.asks = ctypes.create_string_buffer(8 << 20), threading.Lock()
        self.takers = open(out / "takers.txt", "w", encoding="utf-8")
        threading.Thread(target=self.watch, daemon=True).start()

    def processes(self):
        with self.asks:
            return self.processes_now()

    def processes_now(self):
        known, at = {}, ctypes.addressof(self.answer)
        if ctypes.WinDLL("ntdll").NtQuerySystemInformation(5, self.answer, len(self.answer), None) != 0:
            return known
        while True:
            p = Known.from_address(at)
            known[p.pid] = (p.began, p.parent, p.committed >> 20, ctypes.wstring_at(p.name, p.letters[0] // 2) if p.name else "")
            if p.next == 0:
                return known
            at += p.next

    def below(self, pid, known):
        found, at = [pid], 0
        while at < len(found):
            above = found[at]
            found += [p for p, (began, parent, _, _) in known.items() if parent == above and p not in found and began >= known[above][0]]
            at += 1
        return found

    def watch(self):
        told = told_of_a_pause = paused_at = 0
        while True:
            try:
                m = Memory(ctypes.sizeof(Memory))
                ctypes.WinDLL("kernel32").GlobalMemoryStatusEx(ctypes.byref(m))
                commit, memory, now = m.commit >> 20, m.memory >> 20, time.time()
                self.lowest = min(commit, self.lowest or commit)
                is_short = commit < self.least
                if is_short:
                    (self.folder / "short").touch()
                if (commit < self.least + self.PAUSES or memory < self.MEMORY) and not self.is_low:
                    self.is_low, paused_at, told_of_a_pause = True, now, now
                    (self.folder / "wait").touch()
                    self.goes_on.clear()
                elif commit > self.least + self.GOES_ON and memory > self.MEMORY + 1024 and self.is_low:
                    self.is_low, self.waited = False, self.waited + now - paused_at
                    (self.folder / "wait").unlink(missing_ok=True)
                    self.goes_on.set()
                if now - told >= (1 if is_short else 5) or is_short:
                    known = self.processes()
                    if os.getpid() in known:
                        own = set(self.below(os.getpid(), known))
                        if now - told >= (1 if is_short else 5):
                            told, largest = now, sorted(known.items(), key=lambda p: -p[1][2])[:6]
                            text = ", ".join(f"{name}{'*' if pid in own else ''} {size}" for pid, (_, _, size, name) in largest)
                            print(f"{time.strftime('%X')} free {commit} of {m.limit >> 20}, memory {memory}{', starts wait' if self.is_low else ''}; tests {sum(known[p][2] for p in own)} in {len(own)}; {text}", file=self.takers, flush=True)
                            if self.is_low and now - told_of_a_pause >= 60:
                                told_of_a_pause = now
                                print(f"waits       since {now - paused_at:.0f} s, {commit} MB can be committed, {memory} MB of memory are free; {text}", flush=True)
                        if is_short and self.end_the_newest(known, own):
                            time.sleep(0.3)
            except MemoryError:
                pass
            time.sleep(self.EVERY)

    def end_the_newest(self, known, own):
        with self.lock:
            taken = {int(f.name[6:]) for f in self.folder.glob("taken-*")}
            for pid in taken - set(known):
                (self.folder / f"taken-{pid}").unlink(missing_ok=True)
            fresh = lambda pids: [p for p in pids & own if not (self.folder / f"ended-{p}").exists()]
            holds = lambda pid: sum(known[p][2] for p in self.below(pid, known))
            newest = max(fresh(taken) or [p for p in fresh(set(self.programs)) if holds(p) >= self.WORTH_IT], key=lambda p: known[p][0], default=None)
            if newest is None:
                return False
            (self.folder / f"ended-{newest}").touch()
            self.ends += 1
            print(f"{time.strftime('%X')} ended {known[newest][3]} {newest}, it is repeated", file=self.takers, flush=True)
            for pid in self.below(newest, known):
                self.end(pid)
            return True

    def end(self, pid):
        kernel = ctypes.WinDLL("kernel32")
        kernel.OpenProcess.restype = ctypes.c_void_p
        handle = ctypes.c_void_p(kernel.OpenProcess(1, False, pid))
        if handle.value:
            kernel.TerminateProcess(handle, 1)
            kernel.CloseHandle(handle)

    def end_what_it_left(self, pid):
        if not (self.folder / f"ended-{pid}").exists():
            return
        with self.lock:
            left = [p for p, (began, parent, _, _) in self.processes().items() if parent == pid and began >= self.programs[pid]]
            for p in left:
                self.end(p)

    def look_after(self, pid, run):
        pass

    def wait(self):
        self.goes_on.wait()

    def began(self, pid):
        with self.lock:
            self.programs[pid] = self.processes().get(pid, (0,))[0]

    def was_ended(self, pid):
        with self.lock:
            del self.programs[pid]
            mark = self.folder / f"ended-{pid}"
            is_marked = mark.exists()
            mark.unlink(missing_ok=True)
            return is_marked

    def tell(self):
        print(f"memory      at least {self.lowest} MB could be committed, starts waited {self.waited:.0f} s, {self.ends} ended for want of it and repeated", flush=True)


class Wine:
    DRIVE_OF_THE_WHOLE_SYSTEM = "z:"

    def __init__(self, tree):
        at = tree.parts.index("drive_c")
        self.drive, prefix = Path(*tree.parts[: at + 1]), Path(*tree.parts[:at])
        self.environment = {**os.environ, "WINEPREFIX": str(prefix), "WINEDEBUG": "-all", "WINEDLLOVERRIDES": "winedbg.exe=d;mscoree=;mshtml="}
        for name in ("DISPLAY", "WAYLAND_DISPLAY"):
            self.environment.pop(name, None)
        self.quietly("wineboot", "--init")
        self.quietly("wineserver", "--wait")
        (prefix / "dosdevices" / self.DRIVE_OF_THE_WHOLE_SYSTEM).unlink(missing_ok=True)
        self.quietly("wineserver", "--persistent")
        self.quietly("wine", "cmd", "/c", "exit")

    def quietly(self, *command):
        subprocess.run(command, env=self.environment, cwd=self.drive if self.drive.exists() else None, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=True)

    def named(self, path):
        return str(PureWindowsPath("C:\\", *Path(path).relative_to(self.drive).parts))

    def end(self):
        self.quietly("wineserver", "--kill")


def is_in_wine(tree):
    return os.name != "nt" and "drive_c" in tree.parts


class NoRoom:
    is_low, REPEATS = False, float("inf")

    def wait(self):
        pass

    def began(self, pid):
        pass

    def was_ended(self, pid):
        return False

    def end_what_it_left(self, pid):
        pass

    def look_after(self, pid, run):
        pass

    def tell(self):
        pass


def what_is_left(command, chosen, said):
    LONGEST_LINE = 20000
    done = set(re.findall(r"^test (\S+)(?: - should panic)? \.\.\. (?:ok|ignored)\b", said, re.M))
    left = [n for n in chosen if n not in done] or chosen[-1:]
    if not done or sum(len(n) + 1 for n in left) > LONGEST_LINE:
        return "", command
    kept = [l for l in said.splitlines() if l.startswith("SKIPPED: ") or re.match(r"test \S+(?: - should panic)? \.\.\. (?:ok|ignored)\b", l) and l.split()[1] not in left]
    threads = next(i for i, word in enumerate(command) if word.startswith("--test-threads="))
    return "".join(l + "\n" for l in kept), [*command[: threads + 1], "--exact", *left]


RUN = "DREAM_RUN_OF_A_TEST"
RUNS = itertools.count()


def all_of(run):
    mark = f"{RUN}={run}".encode()
    for pid in (int(p.name) for p in Path("/proc").iterdir() if p.name.isdigit()):
        try:
            if mark in Path(f"/proc/{pid}/environ").read_bytes().split(b"\0"):
                yield pid
        except OSError:
            pass


def end_all_of(run):
    for pid in all_of(run):
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass


class RoomInWine(NoRoom):
    EVERY, A_START_TAKES_LESS_THAN, REPEATS = 10, 60, 3

    def __init__(self):
        self.runs, self.ended, self.repeated = {}, set(), 0

    def began(self, pid):
        self.runs[pid] = (time.time(), {})

    def look_after(self, pid, run):
        now = time.time()
        looked, since = self.runs[pid]
        if now - looked < self.EVERY or pid in self.ended:
            return
        not_started = [p for p in all_of(run) if self.is_not_started(p)]
        since = {p: since.get(p, now) for p in not_started}
        self.runs[pid] = (now, since)
        if any(now - s >= self.A_START_TAKES_LESS_THAN for s in since.values()):
            self.ended.add(pid)
            end_all_of(run)

    def is_not_started(self, pid):
        try:
            maps = Path(f"/proc/{pid}/maps").read_text(errors="replace")
        except OSError:
            return False
        return "/ntdll.dll" in maps and "/kernel32.dll" not in maps

    def was_ended(self, pid):
        del self.runs[pid]
        if pid not in self.ended:
            return False
        self.ended.remove(pid)
        self.repeated += 1
        return True

    def tell(self):
        print(f"wine        {self.repeated} runs were ended because it had begun a program and not started it; what is left of one is repeated, {self.REPEATS} times at most", flush=True)


def said_by(command, room, limit, chosen=(), **options):
    before, run, repeats = "", f"{os.getpid()}-{next(RUNS)}", 0
    options["env"] = {**options["env"], RUN: run}
    while True:
        room.wait()
        child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), **options)
        room.began(child.pid)
        worked, is_late = 0, False
        while True:
            try:
                said = child.communicate(timeout=1)[0]
                break
            except subprocess.TimeoutExpired:
                if child.poll() is not None:
                    room.end_what_it_left(child.pid)
                if not is_late:
                    room.look_after(child.pid, run)
                worked += 0 if room.is_low else 1
                if worked >= limit and not is_late:
                    is_late = True
                    if os.name == "nt":
                        subprocess.run(["taskkill", "/T", "/F", "/PID", str(child.pid)], capture_output=True)
                    else:
                        end_all_of(run)
        repeats += 1
        if not room.was_ended(child.pid) or repeats > room.REPEATS:
            return before + said.decode("utf-8", "replace").replace("\r\n", "\n"), "too late" if is_late else child.returncode
        if chosen:
            before, command = what_is_left(command, chosen, before + said.decode("utf-8", "replace").replace("\r\n", "\n"))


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


def run_one(tree, test, threads, limit, more, environment, out, room, started=lambda program: [program]):
    program = started(tree / test["file"])
    start = time.time()
    options = {"cwd": tree / test["crate"], "env": environment}
    listed = said_by([*program, "--list"], room, limit, **options)[0]
    known = [l[: -len(": test")] for l in listed.splitlines() if l.endswith(": test")]
    of_these = known if not more else [l[: -len(": test")] for l in said_by([*program, "--list", *more], room, limit, **options)[0].splitlines() if l.endswith(": test")]
    said, ended = said_by([*program, f"--test-threads={threads}", *more], room, limit, of_these, **options)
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
        "ended": ended,
        "skipped": re.findall(r"^SKIPPED: (.*)$", said, re.M),
        "known": sorted({n.rsplit("::", 1)[-1] for n in known}),
    }


def generate(tree, name, first, cores, environment, out, room):
    keep = out / "kept" / name
    shutil.rmtree(keep, ignore_errors=True)
    keep.mkdir(parents=True)
    own = {"DREAM": str(tree / "target" / "fastrel" / "dream.exe"), "DREAM_FUZZ_KEEP": str(keep), "PYTHONUTF8": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    command = [sys.executable, tree / "crates" / "dreamfuzz" / f"{name}.py", str(first), str(GENERATORS[name]), str(cores)]
    start = time.time()
    said, ended = said_by(command, room, float("inf"), cwd=keep, env={**environment, **own})
    (out / f"generator-{name}.txt").write_text(said, "utf-8")
    print(f"{'ok  ' if ended == 0 else 'FAIL'} {time.time() - start:7.1f} s {GENERATORS[name]} programs from {first}  generator/{name}", flush=True)
    return ended == 0


def run(tree, only, cores, at_once, limit, least, out, with_screen, first_seed, more):
    if os.name == "nt":
        keep_to_itself(cores)
    listing = json.loads((tree / "tests-on-windows.json").read_text())
    out.mkdir(parents=True, exist_ok=True)
    scratch = tree / "target" / "tmp"
    for own in ("temporary", "local"):
        (scratch / own).mkdir(parents=True, exist_ok=True)
    environment = {"DREAM_VERIFY": "1", **os.environ, "DREAM_WAITS_FOR_STD": "1", "RUST_TEST_THREADS": str(cores), "DREAM_CPUS": str(cores), "TMP": str(scratch / "temporary"), "TEMP": str(scratch / "temporary"), "LOCALAPPDATA": str(scratch / "local")}
    room = NoRoom()
    started, wine = lambda program: [program], None
    if is_in_wine(tree):
        wine = Wine(tree)
        started = lambda program: ["wine", wine.named(program)]
        room = RoomInWine()
        environment = {**environment, **wine.environment, "LOCALAPPDATA": wine.named(scratch / "local")}
        for name in ("TMP", "TEMP", *(name for name in ("DISPLAY", "WAYLAND_DISPLAY") if name in environment)):
            del environment[name]
    if os.name == "nt":
        environment["DREAM_ROOM"] = str(scratch / "room")
        room = Room(scratch / "room", out, least)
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
    has_node = shutil.which("node") and not wine
    left_out = [] if has_node else sorted({f"{t['crate']}/{t['name']}" for t in chosen} & NEEDS_NODE)
    chosen = [t for t in chosen if f"{t['crate']}/{t['name']}" not in left_out]
    first = {name: i for i, name in enumerate(LONGEST_FIRST)}
    chosen.sort(key=lambda t: (first.get(f"{t['crate']}/{t['name']}", len(first)), t["crate"] != "crates/dream"))
    beside_each_other = concurrent.futures.ThreadPoolExecutor(at_once)
    for r in (f.result() for f in concurrent.futures.as_completed([beside_each_other.submit(run_one, tree, test, cores, limit, more, environment, out, room, started) for test in chosen])):
        results.append(r)
        bad = r["failed"] + r["without_an_answer"]
        is_right = not bad and r["ended"] == 0
        if not is_right or r["known"]:
            print(f"{'ok  ' if is_right else 'FAIL'} {r['seconds']:7.1f} s {len(r['passed']):4} passed {len(bad):3} failed {len(r['skipped']):3} skipped {len(r['ignored']):3} ignored  {r['crate']}/{r['name']}" + ("" if is_right else f"  (ended with {r['ended']}): {' '.join(bad)}"), flush=True)
    generators = [g for g in GENERATORS if not wine and (not only or any(o in f"generator/{g}" for o in only))]
    are_wrong = [g for g in generators if not generate(tree, g, first_seed, cores, environment, out, room)]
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
    if wine:
        wine.end()
        print("left out    generators: they start programs as Windows does, and this is wine")
    room.tell()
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
    running.add_argument("--least", type=int, default=2048, help="megabytes that can still be committed: below it the newest test is ended and repeated later, and 1024 above it nothing new starts")
    running.add_argument("--out", type=Path)
    running.add_argument("--with-screen", action="store_true", help="also what opens windows and uses the graphics card")
    running.add_argument("--first-seed", type=int, default=int(time.time()) // 86400 * 10000, help="of the programs that generators write, another one each day")
    running.add_argument("more", nargs="*")
    a = parser.parse_args()
    if a.mode == "pack":
        pack(a.at, a.out)
    else:
        run(a.tree.resolve(), a.only, a.cores, a.at_once, a.limit, a.least, a.out or a.tree.resolve() / "target" / "said", a.with_screen, a.first_seed, a.more)


main()
