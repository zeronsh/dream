import collections
import concurrent.futures
import json
import os
import pathlib
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
DREAM = os.environ.get("DREAM") or str(ROOT / "target/fastrel/dream")
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or tempfile.mkdtemp(prefix="dream-sessions-"))
STEPS = int(os.environ.get("STEPS_IN_A_SESSION") or 20)
PATIENCE = 120
WORKSPACE = ["packages/regex", "packages/walk", "packages/terminal", "packages/html", "apps/dgrep", "apps/ddu"]
PROGRAMS = [[p] for p in ["tests/edit", "tests/edit_far", "apps/dfd", "apps/djq", "apps/dawk", "examples/search", "examples/kv", "examples/archive", "examples/chess", "examples/quill", "examples/quorum", "examples/actors", "examples/web"]] + [WORKSPACE] * 4
MANIFEST = "dream.toml"
SETTINGS = [{}, {"DREAM_SHOW_EVERY_CRASH": "1"}, {"DREAM_SHOW_EVERY_CRASH": "1", "DREAM_REFRESH": "always"}, {"DREAM_SHOW_EVERY_CRASH": "1", "DREAM_UNPACKED_AT_ONCE": "1"}]
QUESTIONS = ["hover", "hover", "definition", "references", "documentHighlight", "completion"]
FAULTS = ("internal", "panicked", "bug", "stopped working")
WORD = re.compile(r'[A-Za-z_]\w*|\d+|"[^"\n{}\\]*"|[-+*/%&|^<>=!]=?|[(){}\[\],.:;@?]')
NAME = re.compile(r"[^\W\d]|\.")
VALUE = re.compile(r"(?:true|false|[A-Z]+|\d+)$")
ITEM = re.compile(r"(?:@|pub |fn |struct |enum |const |impl |trait |service |law |test |macro |error |use )")
FAMILIES = [["+", "-", "*", "%"], ["<", "<=", ">", "=="], ["true", "false"], ["let", "var"], ["u8", "u32", "u64", "usize", "i64", "str"], ["requires", "ensures"], ["Some", "None", "Ok"], ["(", ")"], ["{", "}"], ["Out", "Alloc"], ["pub", "mut", "move", ""]]
LINES = ["", "    let unused = 7", "    assert 1 < 2", "// a remark", "// 日本 😀", "    {", "@inline", "@derive(Eq)", "use std.map", "fn helper(n: u32) -> u32 { n +% 1 }", 'test "extra" { assert 1 + 1 == 2 }', "@case(1, 2)\ntest \"cases\"(a: u8, b: u8) { assert a <= b || a > b }"]
WIDE = ["é", "😀", "日本", "a\u0301"]


class Wrong(Exception):
    pass


def project(folders):
    files = {MANIFEST: b'[workspace]\nmembers = ["packages", "apps"]\n'} if len(folders) > 1 else {}
    for folder in folders:
        home = ROOT / folder
        for path in sorted(home.rglob("*")):
            within = path.relative_to(home)
            if path.is_file() and not {"tests", ".dream", "target"} & set(within.parts) and path.stat().st_size < 400_000:
                files[str(path.relative_to(ROOT) if len(folders) > 1 else within)] = path.read_bytes()
    return {name: data.decode() if name.endswith((".dream", ".toml", ".lock")) else data for name, data in files.items()}


def write(folder, files, before):
    for name, text in files.items():
        if before.get(name) != text:
            path = folder / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text.encode() if isinstance(text, str) else text)
    for name in before.keys() - files.keys():
        path = folder / name
        path.unlink()
        while path.parent != folder and not any(path.parent.iterdir()):
            path = path.parent
            path.rmdir()


def changed(r, text):
    words, lines = list(WORD.finditer(text)), text.split("\n")
    kind = r.randrange(9)
    if kind < 4 and words:
        word = r.choice(words)
        old = word.group()
        if old.isdigit():
            new = r.choice(["0", "1", "255", "65536", str(int(old) + 1)])
        elif old[0] == '"' and len(old) > 2:
            new = r.choice(['""', old[:-1] + r.choice(["!", *WIDE]) + '"'])
        else:
            near = [f for f in FAMILIES if old in f]
            new = r.choice(near[0]) if near and r.random() < 0.8 else r.choice([r.choice(words).group(), "", old + "_new"])
        return text[: word.start()] + new + text[word.end() :]
    at = r.randrange(len(lines))
    if kind == 4:
        lines.insert(at, r.choice(LINES))
    elif kind == 5:
        lines.insert(r.randrange(len(lines)), lines[at] if r.random() < 0.5 else lines.pop(at))
    elif kind == 6:
        lines.pop(at)
    elif kind == 7:
        lines[at] += " // " + r.choice(WIDE)
    else:
        starts = [i for i, line in enumerate(lines) if ITEM.match(line)] + [len(lines)]
        k = r.randrange(len(starts))
        item = lines[starts[k] : starts[min(k + 1, len(starts) - 1)]]
        del lines[starts[k] : starts[k] + len(item)]
        to = r.choice([0, len(lines), *starts[:k]])
        lines[to:to] = item * r.randrange(3)
    return "\n".join(lines)


def width(text, units):
    return len(text.encode()) if units == "utf-8" else len(text.encode("utf-16-le")) // 2


def position(text, at, units):
    return {"line": text.count("\n", 0, at), "character": width(text[text.rfind("\n", 0, at) + 1 : at], units)}


def difference(old, new):
    start = len(os.path.commonprefix([old, new]))
    rest = len(os.path.commonprefix([old[start:][::-1], new[start:][::-1]]))
    return start, len(old) - rest, new[start : len(new) - rest]


def as_text(x):
    return json.dumps(x, sort_keys=True, ensure_ascii=False)


class Server:
    def __init__(self, folder, units, settings):
        self.folder, self.units, self.count, self.closed = folder, units, 0, False
        self.answers, self.published, self.logs = {}, {}, []
        self.changed = threading.Condition()
        self.process = subprocess.Popen([DREAM, "lsp"], cwd=folder, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env={**os.environ, "NO_COLOR": "1", "DREAM_WAITS_FOR_STD": "1", **settings})
        threading.Thread(target=self.read, daemon=True).start()
        document = {"publishDiagnostics": {"versionSupport": True, "relatedInformation": True}, "completion": {"completionItem": {"snippetSupport": True}}}
        self.answer(self.ask("initialize", {"capabilities": {"general": {"positionEncodings": [units]}, "textDocument": document}}))
        self.tell("initialized", {})

    def read(self):
        out = self.process.stdout
        while header := out.readline():
            length = int(header.split(b":")[1])
            while out.readline() != b"\r\n":
                pass
            message = json.loads(out.read(length).decode().replace(str(self.folder), "@"))
            with self.changed:
                params = message.get("params")
                if "method" not in message:
                    self.answers[message["id"]] = {k: message[k] for k in ("result", "error") if k in message}
                elif message["method"] == "textDocument/publishDiagnostics":
                    self.published[params["uri"]] = (sorted(params["diagnostics"], key=as_text), params.get("version"))
                elif message["method"] == "window/logMessage":
                    self.logs.append(params["message"])
                self.changed.notify_all()
        with self.changed:
            self.closed = True
            self.changed.notify_all()

    def send(self, message):
        body = json.dumps({"jsonrpc": "2.0", **message}).encode()
        try:
            self.process.stdin.write(b"Content-Length: %d\r\n\r\n%b" % (len(body), body))
            self.process.stdin.flush()
        except BrokenPipeError:
            raise Wrong("the server has ended")

    def tell(self, method, params):
        self.send({"method": method, "params": params})

    def ask(self, method, params):
        self.count += 1
        self.send({"id": self.count, "method": method, "params": params})
        return self.count

    def answer(self, number):
        with self.changed:
            self.changed.wait_for(lambda: number in self.answers or self.closed, PATIENCE)
            if number not in self.answers:
                raise Wrong("the server has ended" if self.closed else "a question gets no answer")
            return self.answers[number]

    def about(self, name, **more):
        return {"textDocument": {"uri": f"file://{self.folder / name}", **more}}

    def opens(self, name, text):
        self.tell("textDocument/didOpen", self.about(name, languageId="dream", version=1, text=text))

    def workers(self):
        if not pathlib.Path("/proc/self/task").exists():
            return [int(child) for child in subprocess.run(["pgrep", "-P", str(self.process.pid)], capture_output=True, text=True).stdout.split()]
        found = []
        for task in pathlib.Path(f"/proc/{self.process.pid}/task").glob("*/children"):
            try:
                found += map(int, task.read_text().split())
            except OSError:
                pass
        return found

    def settle(self):
        end, quiet = time.time() + PATIENCE, 0
        self.answer(self.ask("textDocument/codeAction", {}))
        time.sleep(0.05)
        while quiet < 3:
            if time.time() > end:
                raise Wrong("the server does not come to rest")
            self.answer(self.ask("textDocument/codeAction", {}))
            quiet = 0 if self.workers() else quiet + 1
            time.sleep(0.005)

    def shown(self):
        return {name: found[0] for name, found in self.published.items() if found[0]}

    def end(self):
        self.process.kill()
        self.process.wait()


class Session:
    def __init__(self, seed, home):
        self.r = r = random.Random(seed)
        self.home = home
        self.base = project(PROGRAMS[seed % len(PROGRAMS)])
        self.units = r.choice(["utf-8", "utf-16"])
        self.disk, self.open, self.version, self.done = dict(self.base), {}, {}, []
        self.killed = False
        self.folder = home / "kept"
        write(self.folder, self.disk, {})
        self.server = Server(self.folder, self.units, SETTINGS[seed % len(SETTINGS)])

    def modules(self, wanted=lambda name: True):
        return [name for name in self.disk if name.endswith(".dream") and wanted(name)]

    def on_disk(self, files):
        kinds = [(name, 3 if name not in files else 2 if name in self.disk else 1) for name in {**self.disk, **files} if self.disk.get(name) != files.get(name)]
        write(self.folder, files, self.disk)
        self.disk = files
        self.server.tell("workspace/didChangeWatchedFiles", {"changes": [{"uri": f"file://{self.folder / name}", "type": kind} for name, kind in kinds]})

    def opens(self, name):
        self.open[name], self.version[name] = self.disk[name], 1
        self.server.opens(name, self.disk[name])

    def types(self, name, new):
        old, self.open[name] = self.open[name], new
        start, end, text = difference(old, new)
        spot = lambda at: position(old, at, self.units)
        cut = self.r.randrange(len(text) + 1)
        middle = old[:start] + text[:cut] + old[end:]
        then = position(middle, start + cut, self.units)
        within = {"start": spot(start), "end": spot(end)}
        steps = self.r.choice([[{"text": new}], [{"range": within, "text": text}], [{"range": within, "text": text[:cut]}, {"range": {"start": then, "end": then}, "text": text[cut:]}]])
        self.version[name] += 1
        self.server.tell("textDocument/didChange", {**self.server.about(name, version=self.version[name]), "contentChanges": steps})

    def edited(self, name, text):
        return self.base[name] if name in self.base and self.r.random() < 0.3 else changed(self.r, text)

    def act(self):
        r, server = self.r, self.server
        closed = self.modules(lambda name: name not in self.open)
        parts = [name for name in closed if not name.endswith("main.dream")]
        name = r.choice(sorted(self.open)) if self.open else None
        kinds = {"type": 45, "burst": 8, "open": 10, "save": 10, "close": 4, "disk": 8, "remove": 3, "rename": 3, "restore": 10, "manifest": 2, "kill": 2, "pause": 4}
        kind = r.choices(list(kinds), kinds.values())[0] if name else "open"
        if kind == "type":
            self.types(name, self.edited(name, self.open[name]))
        elif kind == "burst":
            for _ in range(r.randrange(2, 7)):
                self.types(name, self.edited(name, self.open[name]))
                time.sleep(r.choice([0, 0.01, 0.05]))
        elif kind == "open" and closed:
            name = r.choice(closed if name else self.modules(lambda name: name.endswith("main.dream")) or closed)
            self.opens(name)
        elif kind == "save":
            self.on_disk({**self.disk, name: self.open[name]})
            server.tell("textDocument/didSave", server.about(name))
        elif kind == "close":
            del self.open[name]
            server.tell("textDocument/didClose", server.about(name))
        elif kind == "disk":
            name = r.choice(self.modules())
            self.on_disk({**self.disk, name: self.edited(name, self.disk[name])})
        elif kind in ("remove", "rename") and parts:
            name = r.choice(parts)
            files = {k: v for k, v in self.disk.items() if k != name}
            if kind == "rename":
                files[name.replace(".dream", "_new.dream")] = self.disk[name]
            self.on_disk(files)
        elif kind == "restore":
            self.on_disk({**self.base})
            for name in sorted(self.open.keys() & self.base.keys()):
                self.types(name, self.base[name])
        elif kind == "manifest" and (listed := [name for name in self.disk if name.endswith(MANIFEST)]):
            name = r.choice(listed)
            self.on_disk({**self.disk, name: changed(r, self.disk[name])})
        elif kind == "kill":
            time.sleep(r.choice([0, 0.04, 0.1]))
            for worker in server.workers():
                try:
                    os.kill(worker, signal.SIGKILL)
                    self.killed = True
                except ProcessLookupError:
                    pass
            server.tell("textDocument/didSave", server.about(name))
        elif kind == "pause":
            time.sleep(r.choice([0.05, 0.3]))
        self.done.append(f"{kind} {name}")

    def question(self):
        name = self.r.choice(sorted(self.open))
        text = self.open[name]
        kind = self.r.choice(QUESTIONS)
        wanted = VALUE if kind == "hover" and self.r.random() < 0.5 else NAME
        words = [w.end() for w in WORD.finditer(text) if wanted.match(w.group())] or [0]
        more = {"context": {"includeDeclaration": self.r.random() < 0.5}} if kind == "references" else {}
        return kind, name, {"position": position(text, self.r.choice(words), self.units), **more}

    def step(self):
        r = self.r
        self.done.clear()
        for _ in range(r.choice([1, 1, 1, 2, 3])):
            self.act()
            if self.open and r.random() < 0.3:
                kind, name, more = self.question()
                asked = self.server.ask(f"textDocument/{kind}", {**self.server.about(name), **more})
                if r.random() < 0.3:
                    self.server.tell("$/cancelRequest", {"id": asked})
        self.server.settle()
        return self.compare() if self.open else "nothing is open"

    def compare(self):
        folder = self.home / "clean"
        shutil.rmtree(folder, ignore_errors=True)
        write(folder, self.disk, {})
        kept, clean = self.server, Server(folder, self.units, {})
        try:
            for name, text in self.open.items():
                clean.opens(name, text)
            clean.settle()
            name = self.r.choice(sorted(self.open))
            everything = {"range": {"start": {"line": 0, "character": 0}, "end": {"line": 10**6, "character": 0}}, "context": {"diagnostics": []}}
            questions = [self.question() for _ in range(4)] + [("semanticTokens/full", name, {}), ("codeAction", name, everything), ("documentSymbol", name, {})]
            if clean.logs:
                questions.clear()
            asked = [[s.ask(f"textDocument/{kind}", {**s.about(name), **more}) for kind, name, more in questions] for s in (kept, clean)]
            for question, one, other in zip(questions, *asked):
                one, other = kept.answer(one), clean.answer(other)
                if question[0] == "codeAction":
                    one, other = (sorted(x.get("result") or [], key=as_text) for x in (one, other))
                if one != other:
                    raise Wrong(f"{as_text(question)}\nkept  {as_text(one)[:600]}\nclean {as_text(other)[:600]}")
            kept.settle()
            for log in clean.logs + kept.logs * (not self.killed):
                if any(fault in log for fault in FAULTS):
                    raise Wrong(log[:3000])
            one, other = kept.shown(), clean.shown()
            if one != other:
                parts = [f"{name}\nkept  {as_text([d for d in one.get(name, []) if d not in other.get(name, [])])[:600]}\nclean {as_text([d for d in other.get(name, []) if d not in one.get(name, [])])[:600]}" for name in sorted({*one, *other}) if one.get(name) != other.get(name)]
                raise Wrong("diagnostics\n" + "\n".join(parts))
            for name in self.open if questions else []:
                last = kept.published.get(f"file://@/{name}", (0, None))[1]
                if last not in (None, self.version[name]):
                    raise Wrong(f"{name}: version {last} was looked at last, not {self.version[name]}")
            self.killed = False
            kept.logs.clear()
            if not questions:
                return "without an answer"
            return "with errors" if any(d["severity"] == 1 for found in other.values() for d in found) else "without errors"
        finally:
            clean.end()


def judge(seed):
    home = KEEP / str(seed)
    shutil.rmtree(home, ignore_errors=True)
    session, counts, step = Session(seed, home), collections.Counter(), 0
    try:
        for step in range(STEPS):
            before = {"disk": {k: v for k, v in session.disk.items() if isinstance(v, str)}, "open": dict(session.open)}
            counts[session.step()] += 1
    except Wrong as why:
        after = {"disk": {k: v for k, v in session.disk.items() if isinstance(v, str)}, "open": session.open}
        (home / "found.json").write_text(json.dumps({"units": session.units, "done": session.done, "before": before, "after": after, "why": str(why)}, ensure_ascii=False, indent=1))
        return seed, counts, f"step {step} of {PROGRAMS[seed % len(PROGRAMS)]}, {session.done}: {why}"
    finally:
        session.server.end()
    shutil.rmtree(home, ignore_errors=True)
    return seed, counts, None


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: sessions.py FIRST_SEED COUNT [JOBS]")
    first, count, jobs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()
    total, bad = collections.Counter(), 0
    with concurrent.futures.ProcessPoolExecutor(jobs) as pool:
        for seed, counts, why in pool.map(judge, range(first, first + count)):
            total += counts
            if why:
                bad += 1
                print(f"seed {seed}, in {KEEP / str(seed)}: {why}", flush=True)
    print(f"{count} sessions, {total.total()} steps ({', '.join(f'{n} {what}' for what, n in sorted(total.items()))}), {bad} failed")
    sys.exit(bool(bad))


if __name__ == "__main__":
    main()
