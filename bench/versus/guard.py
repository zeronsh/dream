import copy, json, re, sys, time

from build import HERE, RIVALS

WON = HERE / "won.json"
SLOW = {"memory", "size", "build", "debug", "tails"}


def write(rows):
    kept = {}
    for r in rows:
        if r.verdict() == "won" and r.group not in SLOW and not r.typical:
            best = r.best()
            kept[f"{r.group}/{r.name}"] = [best, round(r.ratio(best), 2)]
    lines = ",\n".join(f"{json.dumps(k)}: {json.dumps(v)}" for k, v in sorted(kept.items()))
    WON.write_text(f"{{\n{lines}\n}}\n")
    print(f"{WON}: {len(kept)} rows are won")


def measure(groups, o, group, names, who, rounds):
    turn = copy.copy(o)
    turn.row = "^(" + "|".join(sorted({re.escape(n.split("/")[0]) for n in names})) + ")"
    turn.who, turn.rounds, turn.quick = who, rounds, rounds <= 2
    return {f"{r.group}/{r.name}": r for r in groups[group](turn)}


def run(groups, o):
    known, lost, started = json.loads(WON.read_text()), [], time.monotonic()
    chosen = [g for g in groups if (not o.groups or g in o.groups) and any(k.startswith(f"{g}/") for k in known)]
    for group in chosen:
        names = [k.split("/", 1)[1] for k in known if k.startswith(f"{group}/") and re.search(o.row, k.split("/", 1)[1])]
        best = {n: known[f"{group}/{n}"][0] for n in names}
        rivals = {n: w if w in RIVALS else "clang" for n, w in best.items()}
        found = measure(groups, o, group, names, ["dream", *sorted(set(rivals.values()))], 2)
        again = [n for n in names if f"{group}/{n}" not in found or "dream" not in found[f"{group}/{n}"].samples or found[f"{group}/{n}"].verdict() == "lost"]
        if again:
            found = measure(groups, o, group, again, ["dream", *sorted({rivals[n] for n in again})], 7)
        for n in again:
            key = f"{group}/{n}"
            row = found.get(key)
            if row is None or row.verdict() in ("missing", "lost"):
                now = "it is not measured any more" if row is None or "dream" not in row.samples else f"{row.ratio(row.best()):.2f} of {row.best()}"
                lost.append(f"{key}: was won with {known[key][1]} of {known[key][0]}, now {now}")
        print(f"{group}: {len(names)} rows, {time.monotonic() - started:.0f} s", file=sys.stderr, flush=True)
    print("\n".join(lost) if lost else f"all {len(known)} rows that were won are still won")
    return 1 if lost else 0
