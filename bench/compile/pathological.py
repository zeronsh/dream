import sys
from pathlib import Path


def main_of(body, before=""):
    return before + "\nfn main(args: [str])\n    needs Out\n{\n    let seed = args.len as u32\n" + body + "}\n"


def straight(n):
    lines = "".join(f"    x{k % 8} = x{(k + 1) % 8} *% {k * 7 + 3} +% (x{(k + 5) % 8} ^ {k})\n" for k in range(n))
    names = "".join(f"    var x{k} = seed +% {k}\n" for k in range(8))
    total = " ^ ".join(f"x{k}" for k in range(8))
    return main_of(names + lines + f'    Out.println("{{{total}}}")\n')


def branches(n):
    lines = "".join(f"    if x & {1 << k % 20} != 0 {{ x = x *% {k * 2 + 3} }} else {{ y = y +% x ^ {k} }}\n" for k in range(n))
    return main_of("    var x = seed\n    var y = 1u32\n" + lines + '    Out.println("{x ^ y}")\n')


def loops(n):
    lines = "".join(f"    for i in 0..seed +% {k % 9} {{ x = (x ^ i) *% {k * 2 + 3} }}\n" for k in range(n))
    return main_of("    var x = seed\n" + lines + '    Out.println("{x}")\n')


def array_loops(n):
    lines = "".join(f"    for i in 1..64usize {{ xs[i] = xs[i] +% xs[i - 1] *% {k * 2 + 3} }}\n" for k in range(n))
    return main_of("    var xs = [seed; 64]\n" + lines + '    Out.println("{xs[63]}")\n')


def deep_loops(n):
    text = "    var x = seed\n"
    for k in range(n):
        text += "    " * (k + 1) + f"for i{k} in 0..(x & 1) + 1 {{\n" + "    " * (k + 2) + f"x = x *% 31 +% i{k}\n"
    for k in reversed(range(n)):
        text += "    " * (k + 1) + "}\n"
    return main_of(text + '    Out.println("{x}")\n')


def deep_ifs(n):
    text = "    var x = seed\n"
    for k in range(n):
        text += "    " * (k + 1) + f"if x & {1 << k % 16} == 0 {{\n" + "    " * (k + 2) + f"x = x *% 31 +% {k + 1}\n"
    for k in reversed(range(n)):
        text += "    " * (k + 1) + f"}} else {{ x = x ^ {k * 3 + 1} }}\n"
    return main_of(text + '    Out.println("{x}")\n')


def giant_match(n):
    arms = "".join(f"        {k * 3} => x *% {k + 3} +% {k * 5 % 97}\n" for k in range(n))
    return main_of('    Out.println("{pick(seed *% 3, seed)}")\n', f"fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n")


def interpreter(n):
    arms = "".join(f"            {k} => {{\n                r[{k % 16}] = r[{(k + 1) % 16}] +% r[{(k * 7 + 2) % 16}] *% {k + 3}\n                pc = pc *% 5 +% {k}\n            }}\n" for k in range(n))
    return main_of(f"    var r = [seed; 16]\n    var pc = seed\n    var steps = 0u32\n    while steps < 1000 {{\n        steps += 1\n        match pc % {n} {{\n{arms}            _ => pc = 0\n        }}\n    }}\n" + '    Out.println("{r[0] ^ r[7]}")\n')


def stores(n):
    lines = "".join(f"    xs[{k * 13 % 256}] = xs[{(k * 29 + 5) % 256}] +% {k}\n" for k in range(n))
    return main_of("    var xs = [seed; 256]\n" + lines + '    Out.println("{xs[3]}")\n')


def indexed_stores(n):
    lines = "".join(f"    xs[(seed +% {k}) as usize & 255] = xs[(seed *% {k + 3}) as usize & 255] +% {k}\n" for k in range(n))
    return main_of("    var xs = [seed; 256]\n" + lines + '    Out.println("{xs[3]}")\n')


def live_values(n):
    first = "".join(f"    let a{k} = seed *% {k * 2 + 3} ^ {k}\n" for k in range(n))
    total = "".join(f"    x = x *% 3 +% a{k}\n" for k in range(n))
    return main_of(first + "    var x = seed\n" + total + '    Out.println("{x}")\n')


def call_chain(n):
    functions = "fn f0(x: u32) -> u32 { x +% 1 }\n" + "".join(f"fn f{k}(x: u32) -> u32 {{ f{k - 1}(x *% {k + 2}) ^ f{k - 1}(x +% {k}) }}\n" for k in range(1, n))
    return main_of(f'    if seed > 100 {{ Out.println("{{f{n - 1}(seed)}}") }}\n    Out.println("{{f3(seed)}}")\n', functions)


def one_cycle(n):
    functions = "".join(f"fn f{k}(x: u32) -> u32 {{ if x < {k % 7 + 2} {{ x }} else {{ f{(k + 1) % n}(x - 1) +% f{(k * 7 + 3) % n}(x / 2) }} }}\n" for k in range(n))
    return main_of('    Out.println("{f0(seed + 9)}")\n', functions)


def many_callees(n):
    functions = "".join(f"fn f{k}(x: u32) -> u32 {{\n    var t = x\n    for i in 0..x % 9 {{ t = t *% {k * 2 + 3} ^ i }}\n    t\n}}\n" for k in range(n))
    calls = "".join(f"    x = f{k}(x)\n" for k in range(n))
    return main_of("    var x = seed\n" + calls + '    Out.println("{x}")\n', functions)


def checks(n):
    lines = "".join(f"    x = x / 2 + xs[(x % {k % 50 + 2}) as usize] / {k % 7 + 2}\n" for k in range(n))
    return main_of("    var xs = [seed; 64]\n    var x = seed\n" + lines + '    Out.println("{x}")\n')


SIZES = {
    straight: 4000, branches: 1500, loops: 400, array_loops: 150, deep_loops: 24, deep_ifs: 100, giant_match: 2000, interpreter: 500,
    stores: 2000, indexed_stores: 700, live_values: 2500, call_chain: 1000, one_cycle: 1000, many_callees: 700, checks: 700,
}


def main():
    out, factor = Path(sys.argv[1]), float(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    for make, size in SIZES.items():
        (out / f"{make.__name__}.dream").write_text(make(max(2, int(size * factor))))


main()
