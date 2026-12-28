import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPOILS = [
    ("Heap.free", r"        if class == 0 \{ return \}\n(?=        if class >= SIZE_CLASSES \{ return self\.free_large\(p\) \})", "        ptr_set(p, SPOILED, size)\n"),
    ("Heap.grow", r"        q\.copy_from\(p, old\)\n(?=        if class != 0 \{ self\.give_block\(class, p\) \})", "        ptr_set(p, SPOILED, old)\n"),
    ("SharedArena.give", r"        if is_apart\(size, align\) \{ return self\.give_apart\(p, align\) \}\n        if size == 0 \{ return \}\n(?=        let me = )", "        ptr_set(p, SPOILED, size)\n"),
    ("grow_large", r"            q\.copy_from\(p, old\)\n(?=            self\.free_large\(p\))", "            ptr_set(p, SPOILED, old)\n"),
]
GIVES_BACK = ["keep_chunk", "give_chunk", "share_chunk"]
GUARD = "    if !on_bare() {\n        sys.guard(chunk, bytes)\n        return\n    }\n"


def std_out_of_reach(into):
    shutil.copytree(ROOT / "std", into, ignore=shutil.ignore_patterns(".dream"))
    path = into / "alloc.dream"
    text = path.read_text()
    for name in GIVES_BACK:
        text, n = re.subn(rf"(\nfn {name}\(chunk: usize, bytes: usize[^{{]*\n\{{\n)", lambda m: m[1] + GUARD, text)
        if n != 1:
            sys.exit(f"std/alloc.dream has no `{name}` of the kind this program changes")
    for name, before, spoils in SPOILS:
        text, n = re.subn(before, lambda m: m[0] + spoils, text)
        if n != 1:
            sys.exit(f"std/alloc.dream has no `{name}` of the kind this program changes")
    path.write_bytes(text.encode())


def main():
    if len(sys.argv) < 2:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} COMMAND [ARGS]")
    with tempfile.TemporaryDirectory(prefix="dream-out-of-reach-") as home:
        std = pathlib.Path(home) / "std"
        std_out_of_reach(std)
        sys.exit(subprocess.run(sys.argv[1:], env={**os.environ, "DREAM_STD": str(std)}).returncode)


if __name__ == "__main__":
    main()
