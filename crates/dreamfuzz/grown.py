import argparse
import os
import re
import subprocess
import sys
from pathlib import Path
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = Path(__file__).resolve().parents[2]
TEST = "builds_and_builds_after_an_edit_stay_within_their_budget"
MATTERS = ["crates/*/src", "crates/*/build.rs", "crates/*/Cargo.toml", "crates/runtime", "std", "packages", "apps/dgrep", "Cargo.toml", "Cargo.lock", ".cargo"]
ROW = re.compile(r"^(\w+) +(--\w+|check) +(\d+) +(\d+) +(\d+) +(\d+)$", re.M)
WHEN = ("cold", "after an edit")


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def rows_in(text):
    rows = {}
    for name, mode, *numbers in ROW.findall(text):
        cold, most_cold, edited, most_edited = map(int, numbers)
        rows[name, mode, WHEN[0]] = (cold, most_cold)
        rows[name, mode, WHEN[1]] = (edited, most_edited)
    return rows


class Compilers:
    def __init__(self, folder, target, profile):
        self.folder, self.known = folder, {}
        self.env = dict(os.environ, CARGO_TARGET_DIR=str(target))
        self.command = ["cargo", "test", "-q", "--profile", profile, "-p", "dream", "--test", "budget", "--", "--exact", TEST, "--nocapture"]
        if not folder.exists():
            git("worktree", "add", "-q", "--detach", str(folder), "HEAD")

    def rows(self, commit):
        if commit not in self.known:
            subprocess.run(["git", "checkout", "-q", "--detach", commit], cwd=self.folder, check=True)
            print(f"measures {described(commit)}", file=sys.stderr, flush=True)
            done = subprocess.run(self.command, cwd=self.folder, env=self.env, capture_output=True, text=True)
            self.known[commit] = rows_in(done.stdout)
            if not self.known[commit]:
                print(f"no numbers for {commit}:\n{done.stderr[-2000:]}", file=sys.stderr, flush=True)
        return self.known[commit]


def described(commit):
    return git("log", "-1", "--format=%h %an: %s", commit)[:150]


def growth(rows, commits, row, least, each=False):
    found = []

    def look(first, last):
        more = rows(commits[last])[row][0] - rows(commits[first])[row][0]
        if more < least and (last - first == 1 or not each):
            return
        inside = sorted(range(first + 1, last), key=lambda i: abs(2 * i - first - last))
        middle = next((i for i in inside if row in rows(commits[i])), None)
        if middle is None:
            if more >= least:
                found.append((more, commits[first + 1:last + 1]))
            return
        look(first, middle)
        look(middle, last)

    if len(commits) > 1 and row in rows(commits[0]) and row in rows(commits[-1]):
        look(0, len(commits) - 1)
    return sorted(found, reverse=True)


def main():
    parser = argparse.ArgumentParser(description="says which commits made a build of the compiler's budget dearer")
    parser.add_argument("good", help="the last commit whose budget held")
    parser.add_argument("bad", nargs="?", default="HEAD")
    parser.add_argument("--all", action="store_true", help="look at every row and not only at those above their limit")
    parser.add_argument("--each", action="store_true", help="measure every commit, so that growth is seen beside a saving")
    parser.add_argument("--worktree", type=Path, default=ROOT / "target/grown/worktree")
    parser.add_argument("--target", type=Path, default=ROOT / "target/grown/target")
    parser.add_argument("--profile", default="fastrel")
    given = parser.parse_args()
    good, bad = git("rev-parse", given.good), git("rev-parse", given.bad)
    commits = [good, *git("rev-list", "--reverse", "--first-parent", f"{good}..{bad}", "--", *(f":(glob){p}/**" for p in MATTERS), *(f":(glob){p}" for p in MATTERS)).split()]
    given.worktree.parent.mkdir(parents=True, exist_ok=True)
    compilers = Compilers(given.worktree, given.target, given.profile)
    before, after = compilers.rows(good), compilers.rows(commits[-1])
    if not before or not after:
        sys.exit("one of the ends could not be measured")
    limits = {row: most for row, (_, most) in after.items()}
    if commits[-1] != bad:
        limits = {row: most for row, (_, most) in compilers.rows(bad).items()} or limits
    wanted = [row for row, (used, _) in after.items() if given.all or used > limits[row]]
    if not wanted:
        print(f"every row is within its budget at {described(bad)}")
    for row in wanted:
        used, was = after[row][0], before.get(row, (0, 0))[0]
        print(f"\n{' '.join(row)}: {used:,} of {limits[row]:,} thousand instructions, {used - was:+,} in {len(commits) - 1} commits")
        named = growth(compilers.rows, commits, row, max(used // 500, 1), given.each)
        for more, those in named:
            print(f"  {more:+,}  " + "\n        or  ".join(map(described, those)))
        if not named:
            print("  no commit alone made it noticeably dearer")


if __name__ == "__main__":
    main()
