import concurrent.futures
import csv
import io
import os
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from escaping import escape
from programs import ALONE, BESIDE, EXTENSIONS, FLAGS, INPUTS, PER_RECORD, QUOTED

PLACE = os.path.dirname(os.path.abspath(__file__))


def all_cases():
    cases = []
    names = list(INPUTS)
    for i, program in enumerate(PER_RECORD):
        for j, name in enumerate(names):
            kept = (i + j) % 5 == 0
            cases.append(([program, "@input"], name, "C", kept, False))
        cases.append(([program], names[i % len(names)], "C", False, False))
        cases.append(([program, "@input"], "utf8", "C.UTF-8", True, False))
    for program in ALONE:
        cases.append(([program, "@input"], "table", "C", True, False))
        cases.append(([program], "utf8", "C.UTF-8", False, False))
    for program, name in EXTENSIONS:
        cases.append(([program, "@input"], name, "C", True, True))
        cases.append(([program, "@input"], name, "C.UTF-8", True, True))
    for args, name in FLAGS:
        cases.append((args if "@input" in args else args + ["@input"], name, "C", True, False))
    for program, wanted in QUOTED:
        rows = list(csv.reader(io.StringIO(INPUTS["quoted"], newline="")))
        cases.append((["--csv", program, "@input"], "quoted", "C", True, wanted(rows).encode()))
    return cases


def run(tool, case):
    args, name, locale, _, _ = case
    with tempfile.TemporaryDirectory(dir="/dev/shm") as place:
        with open(os.path.join(place, "input"), "wb") as out:
            out.write(INPUTS[name].encode())
        for name, text in BESIDE.items():
            with open(os.path.join(place, name), "w") as out:
                out.write(text)
        env = {"PATH": "/usr/bin:/bin", "LC_ALL": locale, "TZ": "UTC"}
        given = [a.replace("@input", "input") for a in args]
        with open(os.path.join(place, "input"), "rb") as stdin:
            try:
                r = subprocess.run(tool + given, cwd=place, env=env, stdin=stdin, capture_output=True, timeout=10)
            except subprocess.TimeoutExpired:
                return ("timeout", b"", b"")
    return (r.returncode, r.stdout, r.stderr)


def judge(ours, case, originals):
    got = run(ours, case)[:2]
    if isinstance(case[4], bytes):
        return got, {"rows": (0, case[4])}, "csv" if got == (0, case[4]) else None
    results = {name: run(tool, case)[:2] for name, tool in originals.items()}
    if got == results["gawk"]:
        return got, results, "gawk"
    if case[4]:
        return got, results, None
    if got == results["mawk"] or got == results["posix"]:
        return got, results, "mawk" if got == results["mawk"] else "posix"
    if got[0] == 2 and results["gawk"][0] in (1, 2) and got[1] == results["gawk"][1]:
        return got, results, "refused"
    return got, results, None


def main():
    given = [a for a in sys.argv[1:] if a != "--write"]
    ours = [os.path.abspath(given[0])]
    show = int(given[1]) if len(given) > 1 else 20
    wanted = given[2] if len(given) > 2 else ""
    originals = {"gawk": ["gawk"], "posix": ["gawk", "--posix"], "mawk": ["mawk"]}
    cases = [c for c in all_cases() if wanted in " ".join(c[0])]
    accepted = {}
    known = os.path.join(PLACE, "decided.txt")
    if os.path.exists(known):
        with open(known) as lines:
            for line in lines:
                text, reason = line.rstrip("\n").split(" => ")
                accepted[text] = reason
    with concurrent.futures.ThreadPoolExecutor(5) as pool:
        judged = list(pool.map(lambda c: judge(ours, c, originals), cases))
    counts, shown, told = {}, 0, []
    records = []
    for case, (got, results, how) in zip(cases, judged):
        key = " ".join([case[1], case[2]] + [escape(a.encode()) for a in case[0]])
        if how is None and key in accepted:
            how = "decided"
        counts[how or "DIFFERENT"] = counts.get(how or "DIFFERENT", 0) + 1
        if how is None and shown < show and case[0] not in told:
            shown += 1
            told.append(case[0])
            print("---", key)
            print("  dawk ", got[0], escape(got[1])[:300])
            for name, r in results.items():
                print("  %-5s" % name, r[0], escape(r[1])[:300])
        if case[3] and how:
            records.append("== %s %s %s\n%s > %s\n" % (got[0], case[2], case[1], "".join(" - %s\n" % escape(a.encode()).replace("@input", "input") for a in case[0]), escape(got[1])))
    print(len(cases), "cases:", ", ".join("%s %d" % c for c in sorted(counts.items())))
    if "--write" in sys.argv and not wanted and not counts.get("DIFFERENT"):
        with open(os.path.join(PLACE, "expected.txt"), "w") as out:
            for name, text in INPUTS.items():
                out.write("in %s %s\n" % (name, escape(text.encode())))
            for name, text in BESIDE.items():
                out.write("by %s %s\n" % (name, escape(text.encode())))
            out.write("".join(records))
        print("wrote", len(records), "cases")
    return 1 if counts.get("DIFFERENT") else 0


sys.exit(main())
