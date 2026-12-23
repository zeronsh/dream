import pathlib, re, statistics, subprocess

from build import BUILT, ENV, HERE

HIGHER = re.compile(r"/s$")
LAUNCHER = BUILT / "launcher"


def launcher():
    source = HERE.parent / "outside/spawn.c"
    if not LAUNCHER.exists() or LAUNCHER.stat().st_mtime < source.stat().st_mtime:
        LAUNCHER.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(["cc", "-O2", "-static", source, "-o", LAUNCHER], check=True)
    return LAUNCHER


def once(command, stdin="/dev/null", out="/dev/null", limit=120, env=None, cwd=None):
    job = [launcher(), stdin, out, *command]
    done = subprocess.run([str(x) for x in job], stderr=subprocess.PIPE, env={**ENV, **(env or {})}, timeout=limit, cwd=cwd)
    said, last = done.stderr.decode(errors="replace").rsplit("@ ", 1)
    status, wall, cpu, peak = last.split()
    if int(status):
        raise RuntimeError(f"{command[0]} ended with {status}: {said[-500:]}")
    return float(wall), float(cpu), int(peak) / 1024


class Row:
    def __init__(self, group, name, unit, felt=3, touch=3, typical=False):
        self.group, self.name, self.unit, self.felt, self.touch, self.typical = group, name, unit, felt, touch, typical
        self.samples = {}

    def add(self, who, value):
        self.samples.setdefault(who, []).append(value)

    def cost(self, who):
        return [1 / max(v, 1e-12) if HIGHER.search(self.unit) else v for v in self.samples[who]]

    def value(self, who):
        values = self.samples[who]
        if self.typical:
            return statistics.median(values)
        return max(values) if HIGHER.search(self.unit) else min(values)

    def spread(self, who):
        s = sorted(self.cost(who))
        if len(s) < 3 or s[0] <= 0:
            return 0.0
        return (s[-1] - s[0]) / 2 / statistics.median(s) if self.typical else s[len(s) // 3] / s[0] - 1

    def ratio(self, who):
        a, b = self.value("dream"), self.value(who)
        if HIGHER.search(self.unit):
            a, b = b, a
        return a / b if b > 0 else 1.0 if a <= 0 else 99.0

    def rivals(self):
        return [w for w in self.samples if w != "dream" and "-" not in w]

    def best(self):
        return max(self.rivals(), key=self.ratio)

    def verdict(self):
        if "dream" not in self.samples:
            return "missing"
        if not self.rivals():
            return "alone"
        best = self.best()
        ratio, noise = self.ratio(best), max(0.03, self.spread("dream") + self.spread(best))
        return "lost" if ratio > 1 + noise else "won" if ratio < 1 / (1 + noise) else "even"

    def kept(self):
        return {"unit": self.unit, "felt": self.felt, "touch": self.touch, "typical": self.typical, "samples": self.samples}


def meters(row_of, contenders, rounds, limit=300, agree=False):
    said = {}
    for r in range(rounds):
        turn = contenders[r % len(contenders):] + contenders[:r % len(contenders)]
        for who, command, more in turn:
            env = {**ENV, **more.get("env", {})}
            done = subprocess.run([str(x) for x in command], capture_output=True, text=True, env=env, timeout=limit, stdin=subprocess.DEVNULL, cwd=more.get("cwd"))
            if done.returncode:
                print(f"{who} {pathlib.Path(command[0]).parent.name}: ended with {done.returncode}: {done.stderr[-300:]}")
                continue
            if not done.stdout.strip():
                continue
            if agree and said.setdefault(who, done.stderr) != next(iter(said.values())):
                print(f"{who} {' '.join(map(str, command[1:]))}: {done.stderr.strip()[:80]!r} is not {next(iter(said.values())).strip()[:80]!r}")
                continue
            for line in done.stdout.splitlines():
                name, value, unit = line.rsplit(" ", 2)
                row_of(name, unit).add(who, float(value))

