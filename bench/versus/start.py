import subprocess

from build import ENV, HERE
from kits import entries
from measure import Row
from net import helper, servers


def run(o):
    first, rows, port = helper("first", HERE / "start/first.c"), {}, 10000
    hello, answers = entries("start", o.who), servers(o.who)

    def add(name, unit, who, value, felt=4, touch=5):
        rows.setdefault(name, Row("start", name, unit, felt, touch)).add(who, value)

    for _ in range(2 if o.quick else o.rounds):
        for name, good, count in ("first_output", hello, 200), ("first_answer", answers, 20):
            for who, out in good:
                more = [str(port)] if name == "first_answer" else []
                port += count
                said = subprocess.run([first, out, str(count), *more], capture_output=True, text=True, env=ENV, timeout=60)
                if said.returncode:
                    print(f"{who} {name}: {said.stderr.strip()}")
                    continue
                middle, late = map(float, said.stdout.split())
                add(name, "us", who, middle)
                add(f"{name}/one_in_100", "us", who, late, 3, 3)
    for name, good in ("hello", hello), ("server", answers):
        for who, out in good:
            add(f"size_of_{name}", "KB", who, out.stat().st_size / 1000, 2, 5)
    return list(rows.values())
