import os
import subprocess

BOOK, COMPILER = os.environ.get("DREAM_LOOKED_AT"), os.environ.get("DREAM_COUNTED_COMPILER")


def is_asked(args):
    words = [args] if isinstance(args, (str, bytes, os.PathLike)) else list(args)
    words = [os.fsdecode(w) for w in words]
    asked = next((words[i + 1:] for i, w in enumerate(words) if os.path.normcase(w) == os.path.normcase(COMPILER)), [])
    return any(w[:1].isalpha() and w != "make-std" for w in asked[:1])


def note(args):
    if is_asked(args):
        with open(BOOK, "ab") as book:
            book.write(b".")


if BOOK and COMPILER:
    begin, become = subprocess.Popen.__init__, os.execv

    def begin_and_note(self, args, *more, **named):
        note(args)
        begin(self, args, *more, **named)

    def become_and_note(path, args):
        note([path, *list(args)[1:]])
        become(path, args)

    subprocess.Popen.__init__, os.execv = begin_and_note, become_and_note
