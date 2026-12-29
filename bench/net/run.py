import argparse, json, os, pathlib, re, signal, subprocess, sys, time
os.environ.setdefault("DREAM_VERIFY", "0")

HERE = pathlib.Path(__file__).resolve().parent
EVENTS = ["instructions:u", "instructions:k", "raw_syscalls:sys_enter"]
CASES = {
    "plaintext c1": ["-c", "1"],
    "plaintext c64": ["-c", "64"],
    "plaintext c512": ["-c", "512"],
    "plaintext c4096": ["-c", "4096", "-w", "1"],
    "plaintext c64 p16": ["-c", "64", "-P", "16"],
    "plaintext c4096 p16": ["-c", "4096", "-P", "16", "-w", "1"],
    "json c64": ["-c", "64", "-u", "/json"],
    "1 KB c64": ["-c", "64", "-u", "/bytes/1024"],
    "64 KB c64": ["-c", "64", "-u", "/bytes/65536"],
    "1 MB c16": ["-c", "16", "-u", "/bytes/1048576"],
    "upload 1 KB c64": ["-c", "64", "-u", "/upload", "-b", "1024"],
    "upload 64 KB c64": ["-c", "64", "-u", "/upload", "-b", "65536"],
    "new connection c64": ["-c", "64", "-1"],
    "tls plaintext c1": ["-s", "-c", "1"],
    "tls plaintext c64": ["-s", "-c", "64"],
    "tls plaintext c1024": ["-s", "-c", "1024", "-w", "2"],
    "tls 64 KB c64": ["-s", "-c", "64", "-u", "/bytes/65536"],
    "tls 1 MB c16": ["-s", "-c", "16", "-u", "/bytes/1048576"],
    "tls upload 64 KB c64": ["-s", "-c", "64", "-u", "/upload", "-b", "65536"],
    "tls new connection c64": ["-s", "-c", "64", "-1"],
    "tls resumed c64": ["-s", "-c", "64", "-1", "-r"],
}
H2 = {
    "h2 plaintext c1 m1": ["-c1", "-m1"],
    "h2 plaintext c1 m100": ["-c1", "-m100"],
    "h2 plaintext c64 m1": ["-c64", "-m1"],
    "h2 plaintext c64 m32": ["-c64", "-m32"],
    "h2 64 KB c16 m8": ["-c16", "-m8", "-u/bytes/65536"],
}
SOCKETS = {
    "socket 64 B c1": ["-W", "64", "-c", "1"],
    "socket 64 B c64": ["-W", "64", "-c", "64"],
    "socket 64 B c1024": ["-W", "64", "-c", "1024", "-w", "1"],
    "socket 64 B c64 p16": ["-W", "64", "-c", "64", "-P", "16"],
    "socket 1 KB c64": ["-W", "1024", "-c", "64"],
    "socket 16 KB c64": ["-W", "16384", "-c", "64"],
    "socket 1 MB c16": ["-W", "1048576", "-c", "16"],
}
SOCKETS_ONLY = {"uws", "fastwebsockets", "tungstenite"}
PLAIN_ONLY = {"uring", "epoll", "httpz"}


def fill(name, root, port, secure):
    text = (HERE / "others" / name).read_text()
    for key, value in {"@ROOT@": root, "@PORT@": port, "@SECURE@": secure}.items():
        text = text.replace(key, str(value))
    made = root / name
    made.write_text(text)
    return str(made)


def start(name, home, port):
    root, secure = home / "run", port + 1
    binary = home / "bin" / name
    if subprocess.run(["curl", "-s", "-o", "/dev/null", f"http://127.0.0.1:{port}/"]).returncode != 7:
        sys.exit(f"something else answers at port {port}")
    commands = {
        "nginx": lambda: ["nginx", "-c", fill("nginx.conf", root, port, secure)],
        "h2o": lambda: ["h2o", "-c", fill("h2o.yaml", root, port, secure)],
        "uring": lambda: [str(binary), str(port), "linked"],
        "epoll": lambda: [str(binary), str(port)],
    }
    command = commands.get(name, lambda: [str(binary), str(port), str(secure), str(root)])()
    env = dict(os.environ, GOMAXPROCS="1", GOGC="400")
    log = open(root / f"{name}.out", "w")
    child = subprocess.Popen(["taskset", "-c", "0", *command], env=env, stdout=log, stderr=log, start_new_session=True)
    for _ in range(100):
        time.sleep(0.05)
        if subprocess.run(["curl", "-s", "-o", "/dev/null", f"http://127.0.0.1:{port}/plaintext"]).returncode in (0, 52):
            return child
        if child.poll() is not None:
            break
    sys.exit(f"{name} did not start: {(root / f'{name}.out').read_text()}")


def group(child):
    listed = subprocess.run(["pgrep", "-g", str(child.pid)], capture_output=True, text=True).stdout.split()
    return ",".join(listed)


def count(child, seconds):
    command = ["sudo", "/usr/local/bin/perf", "stat", "-x,", "-e", ",".join(EVENTS), "-p", group(child), "--", "sleep", str(seconds)]
    said = subprocess.run(command, capture_output=True, text=True).stderr
    return [float(line.split(",")[0]) / seconds for line in said.splitlines() if re.match(r"\d+,", line)]


def h1(home, child, port, options, seconds, threads):
    target = port + 1 if "-s" in options else port
    if "-W" in options:
        options = ["-u", "/socket", *options]
    command = [str(home / "bin/load"), "-p", str(target), "-t", str(threads), "-C", "2", "-d", str(seconds), "-a", "0.4", *options]
    load = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    first = load.stdout.readline()
    if not first:
        return {"problem": (load.communicate()[1].strip().splitlines() or ["failed"])[-1]}
    counted = count(child, 0.4)
    rest = float(load.communicate()[0] or 1)
    return json.loads(first) | {"counts": [c / max(rest, 1) for c in counted]}


def h2(home, child, port, options, seconds, threads):
    path = next((o[2:] for o in options if o.startswith("-u")), "/plaintext")
    connections = int(options[0][2:])
    command = ["taskset", "-c", "2-7", "h2load", f"-t{min(threads, connections)}",
               *[o for o in options if not o.startswith("-u")], f"https://localhost:{port + 1}{path}"]

    def rate_of(said):
        found = re.search(r"finished in .*?, ([\d.]+) req/s", said)
        return float(found[1]) if found and "Application protocol: h2" in said else 0

    said = subprocess.run([*command, f"-D{max(round(seconds), 1)}"], capture_output=True, text=True).stdout
    rate = rate_of(said)
    if not rate:
        return {"problem": "no HTTP/2"}
    again = subprocess.Popen([*command, "-D1"], stdout=subprocess.PIPE, text=True)
    time.sleep(0.4)
    counted = count(child, 0.4)
    second = max(rate_of(again.communicate()[0]), 1)
    failed = re.search(r"(\d+) failed, (\d+) errored", said)
    mean = re.search(r"time for request:\s+(\S+)\s+(\S+)\s+(\S+)", said)
    return {"rate": rate, "p50": 0, "p99": 0, "p999": 0, "mean": mean[3], "failed": int(failed[1]) + int(failed[2]),
            "counts": [c / second for c in counted]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("servers", nargs="*", default=["dream", "nginx", "h2o", "hyper", "go", "fasthttp", "httpz", "uring"])
    parser.add_argument("--home", type=pathlib.Path, default=pathlib.Path("/home/user/netbench"))
    parser.add_argument("--only", default="")
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--seconds", type=float, default=1.0)
    parser.add_argument("--threads", type=int, default=5)
    parser.add_argument("--json", type=pathlib.Path)
    given = parser.parse_args()
    signal.signal(signal.SIGTERM, lambda *_: sys.exit("stopped"))
    cases = {name: (h1, o) for name, o in CASES.items()} | {name: (h2, o) for name, o in H2.items()} | {name: (h1, o) for name, o in SOCKETS.items()}
    cases = {name: c for name, c in cases.items() if re.search(given.only, name)}
    best = {}
    running = []
    try:
        for i, name in enumerate(given.servers):
            running.append((name, start(name, given.home, 9000 + 10 * i), 9000 + 10 * i))
        for case, (how, options) in cases.items():
            for _ in range(given.rounds):
                for name, child, port in running:
                    if name in PLAIN_ONLY and (how is h2 or "-s" in options or "-u" in options and name != "httpz"):
                        continue
                    if (name in SOCKETS_ONLY) != ("-W" in options) and name != "dream":
                        continue
                    if name == "h2o" and "/upload" in options:
                        continue
                    row = how(given.home, child, port, options, given.seconds, given.threads)
                    if "rate" in row and row["rate"] > best.get((case, name), {}).get("rate", 0) or (case, name) not in best:
                        best[case, name] = row
            for name in given.servers:
                row = best.get((case, name))
                if row is None:
                    continue
                if "problem" in row:
                    print(f"{case:24}{name:10}{row['problem']}", flush=True)
                    continue
                user, kernel, calls = (row["counts"] + [0, 0, 0])[:3]
                print(f"{case:24}{name:10}{row['rate']:>11,.0f}/s  p50 {row['p50']:>8.0f}  p99 {row['p99']:>8.0f}  p99.9 {row['p999']:>8.0f} us"
                      f"  user {user:>8,.0f}  kernel {kernel:>8,.0f}  calls {calls:>6.2f}", flush=True)
    finally:
        for _, child, _ in running:
            os.killpg(child.pid, signal.SIGKILL)
    if given.json:
        given.json.write_text(json.dumps([{"case": c, "server": s, **row} for (c, s), row in best.items()], indent=1))


main()
