import concurrent.futures, os, pathlib, random, shutil, signal, socket, subprocess, sys, tempfile, time
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent / "connections"
LONGEST = float(os.environ.get("LONGEST") or 60)


def built(dream, mode, home):
    source, out = home / f"source{mode}", home / f"connections{mode}"
    shutil.copytree(HERE, source)
    done = subprocess.run([dream, "build", mode, "--no-cache", "-o", str(out), str(source / "connections.dream")], capture_output=True, text=True, env={**os.environ, "DREAM_DIAGNOSTICS": "text"})
    if done.returncode:
        sys.exit(f"connections.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def closed_sockets_are_cut_off():
    with socket.create_server(("127.0.0.1", 0)) as listener, socket.create_connection(listener.getsockname()) as reader:
        writer = listener.accept()[0]
        writer.setblocking(False)
        try:
            while True:
                writer.send(bytes(1 << 16))
        except BlockingIOError:
            writer.close()
        reader.settimeout(10)
        try:
            while reader.recv(1 << 16):
                pass
        except TimeoutError:
            return True
        return False


def waiting_for(run):
    said = []
    for thread in sorted(pathlib.Path(f"/proc/{run.pid}/task").iterdir()):
        try:
            said.append(f"{thread.name} {(thread / 'syscall').read_text().split()[0]} {(thread / 'stat').read_text().rpartition(')')[2].split()[0]}")
        except (OSError, IndexError):
            pass
    return "; ".join(said)


def ran(program, mode, seed, leaving):
    r = random.Random(seed)
    cores, clients = r.choice([1, 2, 2, 3, 4, 4, 8]), r.choice([1, 3, 10, 30, 100])
    words = [seed, cores, clients, max(2, r.choice([300, 1500]) // clients), r.choice([100, 20000, 200000]), "mixed"]
    if r.random() < 0.5:
        cores, clients = r.choice([2, 2, 3, 4]), r.choice([1, 1, 2, 3])
        words = [seed, cores, clients, 20000 // clients, r.choice([1, 10, 300]), "quick"]
    words.append(leaving)
    name = f"{mode} {' '.join(map(str, words))}"
    run = subprocess.Popen([program, *map(str, words)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    start = time.time()
    try:
        out, err = run.communicate(timeout=LONGEST)
    except subprocess.TimeoutExpired:
        asleep = waiting_for(run)
        os.killpg(run.pid, signal.SIGKILL)
        run.communicate()
        return name, f"no end after {LONGEST:.0f} s: {asleep}", time.time() - start
    took = time.time() - start
    counts = dict(zip(*[iter(out.split()[1:])] * 2)) if out.startswith("right") else {}
    if run.returncode or not counts:
        return name, f"{run.returncode}: {(out + err).strip()[-300:]}", took
    if counts["late"] != "0" and took > LONGEST / 6:
        return name, f"an answer came late: {out.strip()}", took
    if counts["files"] != "0" or int(counts["served"]) < int(counts["opened"]):
        return name, f"connections stay: {out.strip()}", took
    return name, "", took


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: connections.py COMPILER [SECONDS] [SEED], with MODES=-O,--small,--debug JOBS=COUNT PROGRAMS=COUNT LONGEST=SECONDS")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seconds, seed = float(sys.argv[2]) if len(sys.argv) > 2 else 60, int(sys.argv[3]) if len(sys.argv) > 3 else random.randrange(1 << 30)
    home = pathlib.Path(tempfile.mkdtemp(prefix="dream-connections-"))
    modes = (os.environ.get("MODES") or "-O,--small,--debug").split(",")
    jobs, count = int(os.environ.get("JOBS") or 4), int(os.environ.get("PROGRAMS") or 1 << 60)
    right, wrong, slowest = 0, 0, (0, "")
    leaving = "stays" if closed_sockets_are_cut_off() else "leaves"
    if leaving == "stays":
        print("SKIPPED: connections.py, whoever closes a connection before all it sent has arrived, and more than 20 connections one after another: this machine drops what a closed socket still has to send (a rule of its packet filter does), so who reads waits for ever and a port that is used again finds the old connection", flush=True)
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        programs = dict(zip(modes, pool.map(lambda m: built(dream, m, home), modes)))
        until, at, waiting = time.time() + seconds, seed, set()
        while waiting or time.time() < until and at < seed + count:
            while len(waiting) < jobs and time.time() < until and at < seed + count:
                waiting.add(pool.submit(ran, programs[modes[at % len(modes)]], modes[at % len(modes)], at, leaving))
                at += 1
            done, waiting = concurrent.futures.wait(waiting, return_when=concurrent.futures.FIRST_COMPLETED)
            for x in done:
                name, fault, took = x.result()
                right, wrong, slowest = right + (not fault), wrong + bool(fault), max(slowest, (took, name))
                if fault:
                    print(f"WRONG {name}: {fault}", flush=True)
    shutil.rmtree(home, ignore_errors=True)
    print(f"seed {seed}: {right} right, {wrong} WRONG; the slowest took {slowest[0]:.1f} s ({slowest[1]})")
    sys.exit(bool(wrong))


if __name__ == "__main__":
    main()
