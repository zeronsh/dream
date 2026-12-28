import collections, concurrent.futures as cf, os, pathlib, re, subprocess, sys
os.environ.setdefault('DREAM_VERIFY', '1')
OLD, NEW = os.environ['OLD'], os.environ['DREAM']
JOBS = int(os.environ.get('JOBS', '8'))
TARGETS = os.environ.get('TARGETS', 'x86_64-linux').split(',')
MOST = 8


def ask(dream, how, path):
    single = path.suffix == '.dream'
    r = subprocess.run([dream, *how, *([path.name] if single else [])], cwd=path.parent if single else path, capture_output=True, text=True, errors='replace', timeout=900)
    said = r.stdout + r.stderr
    return r.returncode, collections.Counter(re.findall(r'error (E\d+)', said)), said


def judge(x):
    path, target = x
    how = ['check', f'--target={target}'] + ([] if path.suffix == '.dream' else ['--locked'])
    before, was, _ = ask(OLD, how, path)
    now, codes, said = ask(NEW, how, path)
    return path, target, before, now, codes if before == 0 else codes - was, said


def places(root):
    packages = [p.parent for p in root.rglob('dream.toml') if not {'target', '.dream', 'fail', 'fuzz'} & set(p.relative_to(root).parts)]
    inside = set(packages) - {root}
    single = [p for p in root.rglob('*.dream') if p.is_file() and not {"target", "fail", "std", "fuzz", "crates", "expand", "edit", "edit_far"} & set(p.relative_to(root).parts) and not inside & set(p.parents)]
    apart = {p.parent for p in single if p.name == 'main.dream'}
    is_whole = lambda p: not apart & set(p.parents) or re.search(r'^(test |fn main\()', p.read_text(errors='replace'), re.M)
    return sorted(inside) + sorted(p for p in single if is_whole(p))


if __name__ == '__main__':
    root = pathlib.Path(sys.argv[1]).resolve()
    only = sys.argv[2:]
    all_ = [(p, t) for p in places(root) for t in (TARGETS if p.is_dir() else TARGETS[:1]) if not only or any(o in str(p.relative_to(root)) for o in only)]
    seen, first, refused = collections.Counter(), {}, []
    with cf.ThreadPoolExecutor(JOBS) as ex:
        for path, target, before, now, codes, said in ex.map(judge, all_):
            seen['fine with both' if not before and not now else 'refused by both' if before and now else 'NEWLY REFUSED' if now else 'only fine now'] += 1
            if now and (not before or codes):
                refused.append((path, target, codes, before, said))
    print(dict(seen))
    by_code = collections.Counter()
    for *_, codes, _, _ in refused:
        by_code.update(codes)
    print('new errors:', dict(by_code))
    for path, target, codes, before, said in refused:
        print(path.relative_to(root), target, '' if not before else '(refused before too)', dict(codes))
        for line in [l for l in said.splitlines() if re.search(r'error E\d+', l)][:MOST]:
            print('   ', line[:220])
