import os
import pathlib
import re
import tempfile
HERE = pathlib.Path(__file__).resolve().parent
DREAM = os.environ.get('DREAM') or str(HERE.parents[1] / 'target/fastrel/dream')
KEEP = pathlib.Path(os.environ.get('DREAM_FUZZ_KEEP') or tempfile.mkdtemp(prefix='dream-kinds-'))
MODES = (os.environ.get('DREAM_FUZZ_MODES') or '--debug --release --small --interp').split()
HANDLES = (HERE / 'kinds_handles.dream').read_text()
TRUSTED = ('Own<T>.get: ready(self.at, 1)', 'handle: ready(ptr_cast(addr_of(PLACES[n])), 1)', 'word: aligned(ptr_to_int(at))', 'word: ready(ptr_cast(at), 1)')
HEAD = (HERE / 'kinds.dream').read_text()
BITS_THAT_LIE_THE_SAME_ON_WINDOWS = {
    '@bits(4) a: u8': '@bits(4) a: u32',
    '@bits(11) b: i16': '@bits(11) b: i32',
    '@bits(1) c: bool': '@bits(17) c: u32',
    '@bits(5) e: u32': '@bits(29) e: u32',
    'a: k as u8, b: 0, c: k % 2 == 1': 'a: k as u32, b: 0, c: k as u32 % 2',
    'x.set_b(-(k as i16) * 100)': 'x.set_b(-(k as i32) * 100)',
    'if self.c() != (self.a() % 2 == 1)': 'if self.c() != self.a() % 2',
}
if os.name == 'nt':
    for elsewhere, there in BITS_THAT_LIE_THE_SAME_ON_WINDOWS.items():
        assert HEAD.count(elsewhere) == 1, elsewhere
        HEAD = HEAD.replace(elsewhere, there)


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
    head = 'use handles.{Handle, handle, number}\n' + HEAD if 'Handle' in ''.join(parts + calls) else HEAD
    return (head + '\n'.join(parts) + '\n' + main, '\n'.join(want) + '\n')
