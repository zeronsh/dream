import argparse, sys, time

import living, programs, report
from build import RIVALS

GROUPS = {"programs": programs.run, "debug": programs.debug, "tails": living.run("tails"), "change": living.run("change")}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("groups", nargs="*", help=" ".join(GROUPS))
    p.add_argument("--row", default="", help="only rows whose name matches")
    p.add_argument("--who", default=",".join(["dream", *RIVALS]))
    p.add_argument("--rounds", type=int, default=7)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--keep", default="latest")
    p.add_argument("--show", action="store_true", help="print what was kept, measure nothing")
    o = p.parse_args()
    o.who = o.who.split(",")
    if o.show:
        return report.show([r for r in report.load(report.PLACE / f"results/{o.keep}.json") if not o.groups or r.group in o.groups])
    rows = []
    for group in o.groups or GROUPS:
        started = time.monotonic()
        rows += GROUPS[group](o)
        print(f"{group}: {time.monotonic() - started:.0f} s", file=sys.stderr, flush=True)
        report.keep(rows, o.keep)
    report.show(rows)


if __name__ == "__main__":
    main()
