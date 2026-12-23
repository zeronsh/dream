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

    def __enter__(self):
        for _ in range(500):
            try:
                socket.create_connection(("127.0.0.1", self.port)).close()
                return self
            except OSError:
                time.sleep(0.01)
        raise RuntimeError("the server does not answer")

    def __exit__(self, *_):
        os.kill(self.process.pid, signal.SIGKILL)
        self.process.wait()

    def peak(self):
        with open(f"/proc/{self.process.pid}/status") as f:
            return next(int(line.split()[1]) for line in f if line.startswith("VmHWM")) / 1024


def run(o):
    good, load, rows = servers(o.who), helper("load", ROOT / "bench/net/load.c"), {}

    def add(name, unit, who, value, felt, touch, typical=False):
        rows.setdefault(name, Row("net", name, unit, felt, touch, typical)).add(who, value)

    for _ in range(2 if o.quick else min(o.rounds, 5)):
        for who, out in good:
            try:
                with Running(out, "0") as server:
                    for name, connections, together in SETTINGS:
                        job = [load, "-p", server.port, "-c", connections, "-t", min(connections, 2), "-C", 2, "-d", "0.7", "-P", together]
                        said = subprocess.run([str(x) for x in job], capture_output=True, text=True, timeout=30)
                        if said.returncode:
                            print(f"{who} {name}: {said.stderr.strip()}")
                            continue
                        found = json.loads(said.stdout)
                        if not found["rate"]:
                            print(f"{who} {name}: no answers")
                            continue
                        add(f"{name}/answers", "answers/s", who, found["rate"], 4, 4)
                        add(f"{name}/one_in_100", "us", who, found["p99"], 4, 4, True)
                    add("memory", "MB", who, server.peak(), 3, 3)
            except (RuntimeError, subprocess.TimeoutExpired) as e:
                print(f"{who}: {e}")
    return list(rows.values())
