import json, os, subprocess, sys, time
os.environ.setdefault("DREAM_VERIFY", "0")

SETS = {
    'scene': ('100000 1920 1080', '', 100),
    'swarm': ('1000000 1920 1080', '', 60),
    'filters': ('1920 1080', '', 200),
    'damage': ('40000 1920 1080', '40', 300),
}
only = sys.argv[1].split(',') if len(sys.argv) > 1 else list(SETS)
turns = int(sys.argv[2]) if len(sys.argv) > 2 else 10
WHO = [w for w in ('dream', 'metal', 'wgpu') if any(os.path.exists(f'{n}-{w}') for n in only)]


def run(name, args, measured=0):
    env = dict(os.environ)
    if measured:
        if os.path.exists('measured.txt'):
            os.remove('measured.txt')
        env |= {'DYLD_INSERT_LIBRARIES': os.path.abspath('libmeasure.dylib'), 'MEASURE': 'measured.txt', 'MEASURE_FRAMES': str(measured)}
    begun = time.monotonic()
    ended = subprocess.run([f'./{name}', *args], env=env, capture_output=True, text=True, timeout=60)
    took = (time.monotonic() - begun) * 1e3
    if ended.returncode:
        sys.exit(f'STOPPED: {name} {args} ended with {ended.returncode}: {ended.stdout[-300:]} {ended.stderr[-600:]}')
    return took, ended.stdout


for name in only:
    size, last, frames = SETS[name]
    got = {w: {} for w in WHO}
    for w in WHO:
        run(f'{name}-{w}', [*size.split(), '45', f'{name}-{w}.raw', *last.split()])
    pictures = {w: open(f'{name}-{w}.raw', 'rb').read() for w in WHO}
    for w in WHO[1:]:
        a, b = pictures[WHO[0]], pictures[w]
        off = [abs(x - y) for x, y in zip(a, b) if x != y]
        print(f'{name}: {WHO[0]} against {w}: {len(a) == len(b)}, {len(off)} of {len(a)} values differ, {sum(o > 2 for o in off)} by more than 2, greatest {max(off, default=0)}')
    for turn in range(turns):
        for i in range(len(WHO)):
            w = WHO[(i + turn) % len(WHO)]
            took, said = run(f'{name}-{w}', [*size.split(), '1'])
            row = {'start_ms': took, 'first_ms': float(said.split()[-1]) / 1e3}
            run(f'{name}-{w}', [*size.split(), str(frames), 'x.raw', *last.split()] if last else [*size.split(), str(frames)], frames)
            row |= json.load(open('measured.txt'))
            for key, value in row.items():
                got[w].setdefault(key, []).append(value)
    print(f'{name} {size}, {frames} frames, least (middle) of {turns}')
    print(f'{"":16}' + ''.join(f'{w:>28}' for w in WHO))
    for key in got[WHO[0]]:
        cells = [f'{min(got[w][key]):.2f} ({sorted(got[w][key])[turns // 2]:.2f})' for w in WHO]
        print(f'{key:16}' + ''.join(f'{c:>28}' for c in cells), flush=True)
