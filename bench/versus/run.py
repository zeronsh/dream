import argparse, sys, time

import arm, building, guard, kits, net, people, programs, report, start
from build import RIVALS

GROUPS = {"programs": programs.run, "debug": programs.debug, **kits.GROUPS, "start": start.run, "net": net.run, "people": people.run, "build": building.run, "arm": arm.run}


def main():
    p = argparse.ArgumentParser()
    p.add_argument("groups", nargs="*", help=" ".join(GROUPS))
    p.add_argument("--row", default="", help="only rows whose name matches")
    p.add_argument("--who", default=",".join(["dream", *RIVALS]))
    p.add_argument("--rounds", type=int, default=7)
    p.add_argument("--hot", action="store_true", help="for arm: the hottest blocks of the rows that lose")
    p.add_argument("--quick", action="store_true")
    p.add_argument("--keep", default="latest")
    p.add_argument("--show", action="store_true", help="print what was kept, measure nothing")
    p.add_argument("--guard", action="store_true", help="measure only the rows that were won, in a few minutes, and name those that are lost now")
    p.add_argument("--write-won", action="store_true", help="what was kept says from now on what is won")
    o = p.parse_args()
    o.who = o.who.split(",")
    if o.show:
        return report.show([r for r in report.load(report.PLACE / f"results/{o.keep}.json") if not o.groups or r.group in o.groups])
    if o.write_won:
        return guard.write(report.load(report.PLACE / f"results/{o.keep}.json"))
    if o.guard:
        return guard.run(GROUPS, o)
    rows = []
    for group in o.groups or GROUPS:
        started = time.monotonic()
        rows += GROUPS[group](o)
        print(f"{group}: {time.monotonic() - started:.0f} s", file=sys.stderr, flush=True)
        report.keep(rows, o.keep)
    report.show(rows)


if __name__ == "__main__":
    sys.exit(main())
