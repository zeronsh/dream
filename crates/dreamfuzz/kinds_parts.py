import os
import pathlib
import re
import tempfile
HERE = pathlib.Path(__file__).resolve().parent
DREAM = os.environ.get('DREAM') or str(HERE.parents[1] / 'target/fastrel/dream')
KEEP = pathlib.Path(os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-kinds-'))
MODES = (os.environ.get('DREAM_FUZZ_MODES') or '--debug --release --small --interp').split()
HEAD = (HERE / 'kinds.dream').read_text()


def inner(text, name, f):
    while True:
        m = re.search('\\b' + name + '\\(', text)
        if not m:
            return text
        d, j = (1, m.end())
        while d:
            d += {'(': 1, ')': -1}.get(text[j], 0)
            j += 1
        text = text[:m.start()] + f(text[m.end():j - 1]) + text[j:]


def parts(a):
    d, out, cur = (0, [], '')
    for c in a:
        d += {'(': 1, '[': 1, '{': 1, ')': -1, ']': -1, '}': -1}.get(c, 0)
        if c == ',' and d == 0:
            out.append(cur)
            cur = ''
        else:
            cur += c
    return out + [cur]


def whole(parts, calls, want, needs='Out'):
    main = f'fn main() needs {needs} {{\n    provide Alloc = Heap {{}}\n' + '\n'.join(calls) + '\n}\n'
    return (HEAD + '\n'.join(parts) + '\n' + main, '\n'.join(want) + '\n')
