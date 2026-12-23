import hashlib, pathlib, re, subprocess

import data
from build import BUILT, ENV, ROOT, build_all, job
from measure import Row, once
from setup import SOURCES

APPS = ["dgrep", "dfd", "djq", "dawk"]
RG, FD, JAQ, JQ = SOURCES / "ripgrep/rg", SOURCES / "fd/fd-bin", SOURCES / "jaq/jaq-bin", SOURCES / "jq/jq"
BLOOD = SOURCES / "blood/out"
TREE, WORDS, RECORDS, TABLE = "@tree", "@words", "@records", "@table"


def greps(*arguments, where=TREE, gnu=None):
    known = {"dream": ["@dgrep", *arguments, where], "rust": [RG, *arguments, where], "blood": [BLOOD / "bgrep", *arguments, where]}
    return {**known, **({"gcc": ["/usr/bin/grep", *gnu, where]} if gnu else {})}


def finds(*arguments, gnu=None):
    return {"dream": ["@dfd", *arguments, TREE], "rust": [FD, *arguments, TREE], "blood": [BLOOD / "bfd", *arguments, TREE], "gcc": ["/usr/bin/find", TREE, *gnu]}


def queries(*arguments):
    return {"dream": ["@djq", *arguments, RECORDS], "rust": [JAQ, *arguments, RECORDS], "blood": [BLOOD / "bjq", *arguments, RECORDS], "gcc": [JQ, *arguments, RECORDS]}


def awks(program):
    return {"dream": ["@dawk", program, TABLE], "mawk": ["/usr/bin/mawk", program, TABLE], "gawk": ["/usr/bin/gawk", program, TABLE]}


ROWS = {
    "grep_word": greps("gimple_build_call", gnu=["-rI", "gimple_build_call"]),
    "grep_names": greps("-n", r"[a-z]+_optab\b", gnu=["-rInE", r"[a-z]+_optab\b"]),
    "grep_any_case": greps("-i", "-n", "internal compiler error", gnu=["-rIin", "internal compiler error"]),
    "grep_choice": greps("TREE_CODE_CLASS|gen_lowpart|emit_move_insn", gnu=["-rIE", "TREE_CODE_CLASS|gen_lowpart|emit_move_insn"]),
    "grep_many_lines": greps("-n", "int", gnu=["-rIn", "int"]),
    "grep_one_file": greps("-c", "quophaka", where=WORDS, gnu=["-c", "quophaka"]),
    "grep_one_file_set": greps("-c", r"\bka[a-z]* lo[a-z]*\b", where=WORDS, gnu=["-cE", r"\bka[a-z]* lo[a-z]*\b"]),
    "find_all": finds("-u", ".", gnu=["-mindepth", "1"]),
    "find_ending": finds("-u", "-e", "md", ".", gnu=["-name", "*.md"]),
    "find_pattern": finds("-u", "^pr[0-9]+-[12]", gnu=["-regextype", "egrep", "-regex", ".*/pr[0-9]+-[12][^/]*"]),
    "json_field": queries("-c", ".user.name"),
    "json_select": queries("-c", "select(.user.age > 80 and .ok) | {id, price}"),
    "json_group": queries("-s", "-c", "group_by(.user.age) | map({age: .[0].user.age, n: length})"),
    "awk_sum": awks("{ s += $3 } END { print s }"),
    "awk_count": awks("{ n[$2]++ } END { for (k in n) if (n[k] > 25) print k, n[k] }"),
    "awk_pattern": awks("/ka[0-9]+ .* end$/ && $4 > 25 { print $1, $5 }"),
}


def run(o):
    apps = [job("dream", ROOT / f"apps/{name}/main.dream", f"apps/{name}") for name in APPS]
    built = {f"@{out.parent.name}": out for _, _, out, _, _ in build_all(apps)}
    where = {RECORDS: data.records(), TREE: data.tree(), WORDS: data.DATA / "words.txt", TABLE: data.DATA / "table.txt"}
    rows = []
    for name, known in ROWS.items():
        if not re.search(o.row, name):
            continue
        ready = {}
        for who, command in known.items():
            command = [str(where.get(x, built.get(x, x))) for x in command]
            if (who in o.who or who in ("mawk", "gawk")) and pathlib.Path(command[0]).exists():
                ready[who] = command
        row, cpu, peak = Row("people", name, "ms", 5, 4), Row("people", f"{name}/cpu", "ms", 2, 3), Row("people", f"{name}/memory", "MB", 2, 3)
        said = {}
        for who in list(ready):
            done = subprocess.run(ready[who], capture_output=True, env=ENV, stdin=subprocess.DEVNULL, timeout=60)
            said[who] = hashlib.sha256(b"\n".join(sorted(line.rstrip(b"/").removeprefix(b"./") for line in done.stdout.splitlines()))).hexdigest()
            if done.returncode:
                print(f"{who} {name}: ended with {done.returncode}: {done.stderr[-200:]}")
                del ready[who], said[who]
            elif said[who] != said.get("dream", said[who]):
                print(f"{who} {name}: another output, {len(done.stdout.splitlines())} lines")
        for r in range(3 if o.quick else o.rounds + 3):
            names = list(ready)
            for who in names[r % len(names):] + names[:r % len(names)]:
                wall, used, most = once(ready[who], out="/dev/shm/versus.out")
                row.add(who, wall * 1000)
                cpu.add(who, used * 1000)
                peak.add(who, most)
        rows += [row, cpu, peak]
    return rows
