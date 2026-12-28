import random
import re

ODD = '@noinline fn odd_one(n: usize) -> bool { n > 999 }\n'
LARGE = ' '.join(f'if odd_one({k}) {{ panic("odd {k}") }};' for k in range(40))


def end_of(text, at, opens, closes):
    depth = 0
    for i in range(at, len(text)):
        depth += (text[i] == opens) - (text[i] == closes)
        if depth == 0:
            return i
    return len(text)


def apart(text, seed):
    r, out, at = random.Random(seed * 7 + 1), [], 0
    for m in re.finditer(r'((?:@(?:no)?inline\s+)?)((?:pub )?fn \w+(?:<[^(]*?>)?)(?=\()', text):
        if m.start() < at:
            continue
        ends = end_of(text, m.end(), '(', ')')
        body = re.compile(r'[{}]|\n\n').search(text, ends)
        if 'fn(' not in text[m.end():ends] or body is None or body[0] != '{':
            continue
        way = r.choice(['as it is', 'apart', 'apart', 'large', 'large'])
        lines = '\n' * m[1].count('\n')
        out.append(text[at:m.start()])
        out.append({'as it is': m[1], 'apart': '@noinline ' + lines, 'large': lines}[way] + m[2])
        out.append(text[m.end():body.end()] + (' ' + LARGE if way == 'large' else ''))
        at = body.end()
    return ''.join(out) + text[at:]


def layers(r, body, runs):
    for k in range(r.choice([0, 0, 1, 2, 3])):
        how, name = r.choice(['||', 'move ||']), f'layer{k}'
        body = r.choice([f'{{ let {name} = {how} {{ {body} }}; {name}() }}'] * 2 + [f'{f}({how} {{ {body} }})' for f in runs])
    return body
