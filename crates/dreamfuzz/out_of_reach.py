import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
SPOILS = "        if class < SIZE_CLASSES { ptr_set(p, SPOILED, size) }\n"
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
    text, n = re.subn(r"\n        if class == 0 \{ return \}\n(?=        if class >= SIZE_CLASSES \{\n            let chunk = large_at)", lambda m: m[0] + SPOILS, text)
    if n != 1:
        sys.exit("std/alloc.dream has no `Heap.free` of the kind this program changes")
    path.write_text(text)


def main():
    if len(sys.argv) < 2:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} COMMAND [ARGS]")
    with tempfile.TemporaryDirectory(prefix="dream-out-of-reach-") as home:
        std = pathlib.Path(home) / "std"
        std_out_of_reach(std)
        sys.exit(subprocess.run(sys.argv[1:], env={**os.environ, "DREAM_STD": str(std)}).returncode)


if __name__ == "__main__":
    main()
