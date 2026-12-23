import concurrent.futures
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cases import files, fixed_cases
from escaping import escape
from random_inputs import random_inputs
from random_lists import random_lists
from random_programs import random_programs

PLACE = os.path.dirname(os.path.abspath(__file__))
ENVIRONMENT = {"PATH": "/usr/bin:/bin", "HOME": "/nonexistent", "TZ": "UTC", "LC_ALL": "C"}
MOST = 2500


def from_flags():
    for args, name, by_input in fixed_cases():
        if by_input:
            yield args, files[name]
        else:
            yield args + ([] if "--args" in args or "--jsonargs" in args else [name]), b""


def from_test_file(path):
    with open(path, encoding="utf-8", errors="surrogateescape") as f:
        lines = f.read().split("\n")
    at = 0
    fails = False
    while at < len(lines):
        line = lines[at]
        at += 1
        if not line.strip() or line.lstrip().startswith("#"):
            continue
        if line.startswith("%%FAIL"):
            fails = True
            continue
        text = "null" if fails or at == len(lines) else lines[at]
        fails = False
        while at < len(lines) and lines[at].strip():
            at += 1
        yield ["-c", line], text.encode("utf-8", "surrogateescape")


def run(tool, case, place):
    args, text = case
    limited = ["prlimit", "--as=4000000000", tool]
    try:
        r = subprocess.run(limited + args, input=text, capture_output=True, timeout=10, cwd=place, env=ENVIRONMENT)
    except subprocess.TimeoutExpired:
        return None
    return r.returncode, r.stdout, r.stderr


def is_worth_keeping(case, answer):
    text = " ".join(case[0])
    if any(word in text for word in ("now", "localtime", "strflocaltime", "mktime", "import", "include")) and "-L" not in case[0]:
        return False
    return len(case[1]) + len(answer[1]) + len(answer[2]) <= MOST


def record(case, answer):
    args, text = case
    out = ["== %d" % answer[0]]
    out += [" . " + escape(os.fsencode(a)) for a in args]
    out += [" %s %s" % (mark, escape(t)) for mark, t in (("<", text), (">", answer[1]), ("!", answer[2])) if t]
    return "\n".join(out) + "\n"


def shown(case, theirs, ours):
    print(case[0], "<", case[1][:200])
    for name, a, b in zip(("code", "out", "err"), theirs, ours):
        if a != b:
            print("  ", name, a if name == "code" else a[:300], "|||", b if name == "code" else b[:300])


def main():
    original, ours = sys.argv[1:3]
    options = dict(a.split("=", 1) for a in sys.argv[3:] if "=" in a)
    seed, count = int(options.get("seed", 1)), int(options.get("count", 500))
    groups = {
        "flags": lambda: list(from_flags()),
        "programs": lambda: list(random_programs(seed, count)),
        "inputs": lambda: list(random_inputs(seed, count)),
        "lists": lambda: list(random_lists(seed, count)),
        "wide lists": lambda: list(random_lists(seed, count, True)),
        "tests": lambda: [c for path in sys.argv[3:] if path.endswith(".test") for c in from_test_file(path)],
    }
    if "only" in options:
        groups = {options["only"]: groups[options["only"]]}
    kept = []
    with tempfile.TemporaryDirectory() as place, concurrent.futures.ThreadPoolExecutor(int(options.get("threads", 8))) as pool:
        for name, text in files.items():
            os.makedirs(os.path.dirname(os.path.join(place, name)), exist_ok=True)
            with open(os.path.join(place, name), "wb") as f:
                f.write(text)
        for name, make in groups.items():
            cases, differ = make(), 0
            both = lambda case: (run(original, case, place), run(ours, case, place))
            for case, (theirs, got) in zip(cases, pool.map(both, cases)):
                if theirs is None or theirs[0] < 0:
                    continue
                if theirs != got:
                    differ += 1
                    shown(case, theirs, got or (None, b"", b""))
                elif is_worth_keeping(case, theirs) and place.encode() not in theirs[1] + theirs[2]:
                    kept.append(record(case, theirs))
            print(name, len(cases), "cases,", differ, "differ")
    if "write" in options:
        with open(os.path.join(PLACE, options["write"]), "w") as f:
            f.writelines("by %s %s\n" % (name, escape(text)) for name, text in files.items())
            f.writelines(kept)


main()
