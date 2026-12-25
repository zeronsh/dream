import json, os, signal, socket, subprocess, time

import data
from build import BUILT, ENV, ENDINGS, HERE, ROOT, build_all, job
from measure import Row, once
from setup import SOURCES

MODULES = {
    "httpz": (SOURCES / "http.zig/src/httpz.zig", ["metrics", "websocket", "build"]),
    "metrics": (SOURCES / "metrics.zig/src/metrics.zig", []),
    "websocket": (SOURCES / "websocket.zig/src/websocket.zig", ["build"]),
    "build": (HERE / "server/build_options.zig", []),
}
NET = {
    "dream": (HERE / "server/server.dream", {}),
    "clang": (ROOT / "bench/net/epoll_server.c", {}),
    "gcc": (ROOT / "bench/net/epoll_server.c", {}),
    "rust": (HERE / "crates/src/bin/server.rs", {"crate": "crates"}),
    "zig": (HERE / "server/server.zig", {"modules": MODULES, "zig": ["-lc"]}),
    "odin": (HERE / "server/server.odin", {"odin": [f"-collection:sources={SOURCES}"]}),
    "blood": (HERE / "server/server.blood", {"packages": {"http": ".Clock, .Fs, .Net, .Process, .Random, .Scheduler"}}),
}
SETTINGS = [("one_connection", 1, 1), ("sixty_four", 64, 1), ("pipelined", 64, 16)]
PORT = 21000
BURSTS = 4


def servers(who):
    jobs = [job(w, source, "server", **extra) for w, (source, extra) in NET.items() if w in who]
    return [(out.name, out) for _, _, out, _, _ in build_all(jobs)]


def helper(name, source):
    out = BUILT / name
    if not out.exists() or out.stat().st_mtime < source.stat().st_mtime:
        out.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["cc", "-O2", "-pthread", source, "-o", out, "-lssl", "-lcrypto"], check=True)
    return out


class Running:
    count = 0

    def __init__(self, out, cpus):
        Running.count += 1
        self.port = PORT + Running.count % 20000
        self.process = subprocess.Popen(["taskset", "-c", cpus, out, str(self.port), "1"], env=ENV, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def ready(self):
        for _ in range(500):
            try:
                socket.create_connection(("127.0.0.1", self.port)).close()
                return self
            except OSError:
                time.sleep(0.01)
        self.end()
        raise RuntimeError("the server does not answer")

    def end(self):
        os.kill(self.process.pid, signal.SIGKILL)
        self.process.wait()

    def peak(self):
        with open(f"/proc/{self.process.pid}/status") as f:
            return next(int(line.split()[1]) for line in f if line.startswith("VmHWM")) / 1024


def run(o):
    good, load, rows = servers(o.who), helper("load", ROOT / "bench/net/load.c"), {}

    def add(name, unit, who, value, felt, touch, typical=False):
        rows.setdefault(name, Row("net", name, unit, felt, touch, typical)).add(who, value)

    running, silent = [], set()
    try:
        for who, out in good:
            try:
                running.append((who, Running(out, "0").ready()))
            except RuntimeError as e:
                print(f"{who}: {e}")
        for _ in range(4 if o.quick else BURSTS * min(o.rounds, 5)):
            for name, connections, together in SETTINGS:
                for who, server in running:
                    if (who, name) in silent:
                        continue
                    job = [load, "-p", server.port, "-c", connections, "-t", min(connections, 2), "-C", 2, "-d", "0.2", "-P", together]
                    try:
                        said = subprocess.run([str(x) for x in job], capture_output=True, text=True, timeout=30)
                        found = json.loads(said.stdout) if said.returncode == 0 else {"rate": 0}
                        trouble = said.stderr.strip()
                    except subprocess.TimeoutExpired as e:
                        found, trouble = {"rate": 0}, str(e)
                    if not found["rate"]:
                        print(f"{who} {name}: {trouble or 'no answers'}")
                        silent.add((who, name))
                        continue
                    add(f"{name}/answers", "answers/s", who, found["rate"], 4, 4)
                    add(f"{name}/one_in_100", "us", who, found["p99"], 4, 4, True)
        for who, server in running:
            add("memory", "MB", who, server.peak(), 3, 3)
    finally:
        for _, server in running:
            server.end()
    return list(rows.values())
