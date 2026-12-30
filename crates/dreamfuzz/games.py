import collections, concurrent.futures, os, pathlib, random, subprocess, sys, tempfile, threading, time
os.environ.setdefault("DREAM_VERIFY", "1")

HERE = pathlib.Path(__file__).resolve().parent / "games"
OWN = {
    "world": ("workers", [1, 2, 3, 4], [8, 20, 40, 80]),
    "pictures": ("pictures", [10, 30, 60, 200], [8, 20, 40, 80]),
    "replay": ("moves", [5_000, 60_000, 200_000, 600_000], [1, 3, 8]),
    "saves": ("kept", [1, 2, 4], [8, 20, 40, 80]),
}
FRAMES = {"-O": 120, "--release": 120, "--small": 80, "--debug": 25}
END = ".exe" if os.name == "nt" else ""


def built(dream, game, mode, home):
    out = home / f"{game}{mode}{END}"
    done = subprocess.run([dream, "build", mode, "-o", str(out), str(HERE / f"{game}.dream")], capture_output=True, text=True, errors="replace")
    if done.returncode:
        raise SystemExit(f"{game}.dream does not compile with {mode}\n{done.stderr[-3000:]}")
    return out


def wishes(game, seed, frames):
    r = random.Random(seed)
    own, values, limits = OWN[game]
    wished = {"seed": seed, "frames": int(frames * r.choice([0.3, 1, 1, 2])), "limit": r.choice(limits) * 1_000_000, "largest": r.choice([4, 8, 16, 32, 64]) << 20, own: r.choice(values)}
    return [f"{k}={v}" for k, v in wished.items()], [f"cores={r.choice([1, 2, 3, 4, 8])}", f"alloc={r.choice([0, 0, 0, 2])}"]


def said(program, args):
    try:
        run = subprocess.run([str(program), *args], capture_output=True, text=True, errors="replace", timeout=300)
    except subprocess.TimeoutExpired:
        return "no end", ""
    return run.returncode, run.stdout if run.returncode == 0 else (run.stdout + run.stderr)[:600]


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: games.py COMPILER [SEED] [PROGRAMS]\nenvironment: GAMES, MODES, JOBS")
    dream = str(pathlib.Path(sys.argv[1]).resolve())
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else random.randrange(1 << 30)
    count = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    games, modes = (os.environ.get("GAMES") or ",".join(OWN)).split(","), (os.environ.get("MODES") or ",".join(FRAMES)).split(",")
    jobs = int(os.environ.get("JOBS") or max(1, (os.cpu_count() or 2) // 3))
    found, told, lock, began = collections.Counter(), collections.Counter(), threading.Lock(), time.time()
    with tempfile.TemporaryDirectory(prefix="dream-games-", ignore_cleanup_errors=True) as home, concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        ways = [(g, m) for g in games for m in modes]
        programs = dict(zip(ways, pool.map(lambda way: built(dream, *way, pathlib.Path(home)), ways)))

        def one(turn):
            game, alone = games[turn % len(games)], {}
            for mode in modes:
                args, others = wishes(game, seed + turn, FRAMES[mode])
                if args[1] not in alone:
                    alone[args[1]] = said(programs[game, mode], [*args, "cores=1", "alloc=1"])
                right, got = alone[args[1]], said(programs[game, mode], [*args, *others])
                with lock:
                    verdict = "right" if got == right and got[0] == 0 else "WRONG"
                    found[verdict] += 1
                    told[game, mode, verdict] += 1
                    if verdict == "WRONG" and told[game, mode, verdict] <= 3:
                        print(f"WRONG: {game}.dream {mode}", *args, *others, "says", got, "and in one thread", right, flush=True)

        list(pool.map(one, range(count)))
    print(f"seed {seed}: {found['right']} right, {found['WRONG']} WRONG in {time.time() - began:.0f} s")
    sys.exit(found["WRONG"] != 0)


main()
