import re
import sys
import tempfile
from multiprocessing import Pool
from pathlib import Path

import packages

EACH = 66_000
TOOL = 7_000


def sources(lines, seed):
    with tempfile.TemporaryDirectory() as place:
        packages.write(packages.package(lines, seed), Path(place))
        root = Path(place) / "dream"
        return {str(p.relative_to(root)): p.read_text() for p in root.rglob("*.dream")}


def within(text, name, folders):
    return re.sub(r"^use (" + "|".join(folders) + r")\.", rf"use {name}.\1.", text, flags=re.M)


def library(job):
    out, name, lines, seed = job
    texts = sources(lines, seed)
    main = texts.pop("main.dream")
    folders = sorted({path.split("/")[0] for path in texts})
    uses, _, rest = main.partition("\n\n")
    runs = re.findall(r"^use (\w+)\.all\.(\w+)$", uses, flags=re.M)
    root = "\n".join(f"pub use {name}.{domain}.all.{run}" for domain, run in runs)
    root += f"\npub use {name}.core.journal.{{Counting, Journal, Tally}}\npub use {name}.core.trouble.Trouble\n"
    src = out / "packages" / name / "src"
    texts = {f"{name}/{path}": within(text, name, folders) for path, text in texts.items()} | {f"{name}.dream": root}
    for path, text in texts.items():
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        (src / path).write_text(text)
    (src.parent / "dream.toml").write_text(f'[package]\nname = "{name}"\nversion = "1.0.0"\n')
    return len(texts), sum(t.count("\n") for t in texts.values()), sum(len(t) for t in texts.values())


def tool(out, name, lines, seed, needs):
    src = out / "apps" / name
    for path, text in sources(lines, seed).items():
        (src / path).parent.mkdir(parents=True, exist_ok=True)
        (src / path).write_text(text)
    listed = "".join(f'{n} = {{ path = "../../packages/{n}" }}\n' for n in needs)
    (src / "dream.toml").write_text("[dependencies]\n" + listed)
    if needs:
        main = (src / "main.dream").read_text()
        uses = "".join(f"use {n}\n" for n in needs)
        (src / "main.dream").write_text(uses + main)


def main():
    lines, out, seed = int(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1
    names = [f"part_{i}" for i in range(max(1, round(lines / EACH)))]
    with Pool() as pool:
        counts = pool.map(library, [(out, name, EACH, seed + i) for i, name in enumerate(names)])
    tool(out, "alone", TOOL, seed, [])
    tool(out, "some", TOOL, seed, names[:3])
    tool(out, "all", TOOL, seed, names)
    print("%d files, %d lines, %d bytes" % tuple(map(sum, zip(*counts))))


if __name__ == "__main__":
    main()
