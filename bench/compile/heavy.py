import re
import shutil
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
PARTS = ["apps/ember", "apps/djq", "apps/dawk", "apps/ddu", "apps/dfd", "examples/spineless", "examples/dreamfront", "examples/embers"]


def renamed(text, own, within):
    use = lambda m: f"{m[1]}{within}.{m[2]}" if m[2].split(".")[0] in own else m[0]
    text = re.sub(r"^(\s*(?:pub )?use )([\w.]+)", use, text, flags=re.M)
    return re.sub(r"^fn main\(", "pub fn main_of_it(", text, flags=re.M)


def copied(source, out):
    files = [f for f in sorted(source.rglob("*.dream")) if not {"tests", "bench", ".dream"} & set(f.relative_to(source).parts)]
    own = {f.relative_to(source).parts[0].removesuffix(".dream") for f in files}
    lines = 0
    out.mkdir(parents=True)
    for f in source.iterdir():
        if f.is_file() and f.suffix not in (".dream", ".toml", ".lock", ".expect", ".proofs"):
            shutil.copy(f, out.parent / f.name)
    for f in files:
        text = renamed(f.read_text(), own, out.name)
        lines += text.count("\n")
        place = out / f.relative_to(source)
        place.parent.mkdir(parents=True, exist_ok=True)
        place.write_text(text)
    return lines


def main():
    out = Path(sys.argv[1])
    dependencies, lines, uses, calls = set(), 0, "use std.machine.Machine\n", ""
    needs = set()
    for part in PARTS:
        source, name = ROOT / part, part.split("/")[1] + "_part"
        toml = source / "dream.toml"
        if toml.exists() and "[dependencies]\n" in (text := toml.read_text()):
            dependencies |= {x for x in text.split("[dependencies]\n")[1].split("\n[")[0].splitlines() if x}
        lines += copied(source, out / name)
        uses += f"use {name}.main as {name}_main\n"
        head = re.search(r"^fn main\((.*?)\)(.*?)\{\n", (source / "main.dream").read_text(), flags=re.M | re.S)
        needs |= set(re.findall(r"\w+", head[2].split("needs")[1].split("fails")[0]))
        calls += f'        "{name}" => {{ {name}_main.main_of_it({"args" if head[1] else ""}){" catch { _ => {} }" if "fails" in head[2] else ""} }}\n'
    (out / "main.dream").write_text(f'{uses}\nfn main(args: [str])\n    needs {", ".join(sorted(needs))}\n{{\n    match args.at(1) else {{ "" }} {{\n{calls}        _ => Out.println("nothing"),\n    }}\n}}\n')
    (out / "dream.toml").write_text("[dependencies]\n" + "\n".join(sorted(dependencies)) + "\n")
    print(lines, "lines")


main()
