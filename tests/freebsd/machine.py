import argparse
import concurrent.futures
import json
import os
import pathlib
import shlex
import shutil
import subprocess
import sys
import tempfile
import time

RELEASE = "15.2-RELEASE"
SITE = "https://download.freebsd.org/releases"
TARGET = "x86_64-unknown-freebsd"
ON_ARM = "--arm" in sys.argv
KIND, SYSTEM, ARCH = ("arm64-aarch64", "arm64/aarch64", "aarch64") if ON_ARM else ("amd64", "amd64/amd64", "x86_64")
IMAGE = f"FreeBSD-{RELEASE}-{KIND}-BASIC-CLOUDINIT-ufs.qcow2"
ROOT = pathlib.Path(__file__).resolve().parents[2]
HOME = pathlib.Path(os.environ.get("DREAM_FREEBSD", pathlib.Path.home() / ".cache/dream-freebsd")) / ("arm" if ON_ARM else "")
PORT = int(os.environ.get("DREAM_FREEBSD_PORT", "2298")) + ON_ARM
CORES = max(1, min(6, (os.cpu_count() or 2) - 2))
MEMORY = "3G" if ON_ARM else "6G"
USER = "user"
SHARED = ["crates", "std", "tests", "examples", "apps", "packages", "bench", "editors", "Cargo.toml", "Cargo.lock", "install.sh"]
ALONE = {"budget", "cost", "waiting", "growth", "memory"}
NEED_RUST = {"gpu"}
LIMIT = 3600
SURROUNDINGS = "ulimit -s 8192 && PATH=/usr/local/bin:$PATH DREAM_WAITS_FOR_STD=1 DREAM_VERIFY=1"
TOOLS = {"bin/node": "node", "bin/git": "git", "bin/python3": "python3", "bin/objdump": "binutils", "bin/bash": "bash", "lib/libvulkan.so.1": "vulkan-loader", "lib/libvulkan_lvp.so": "mesa-dri"}

FIRST_START = """#!/bin/sh
pw useradd -n {user} -u 1000 -m -d /home/{user} -s /bin/sh -G wheel
for d in /root /home/{user}; do mkdir -p $d/.ssh; echo '{key}' > $d/.ssh/authorized_keys; chmod 700 $d/.ssh; done
mkdir -p {root}
chown -R {user}:{user} /home/{user} {root}
echo 'PermitRootLogin prohibit-password' >> /etc/ssh/sshd_config
echo 'UseDNS no' >> /etc/ssh/sshd_config
echo 'MaxStartups 100' >> /etc/ssh/sshd_config
echo 'MaxSessions 100' >> /etc/ssh/sshd_config
sysrc sshd_enable=YES sendmail_enable=NONE fsck_y_enable=YES
service sshd restart
"""


def run(command, **more):
    return subprocess.run([str(c) for c in command], check=True, **more)


def fetched(url, file):
    if not file.exists():
        part = file.with_suffix(".part")
        run(["curl", "-fsSL", "-o", part, url])
        part.rename(file)
    return file


def ssh_options():
    return ["-q", "-i", HOME / "key", "-o", "StrictHostKeyChecking=no", "-o", "UserKnownHostsFile=/dev/null", "-o", "ConnectTimeout=5",
            "-o", "ControlMaster=auto", "-o", f"ControlPath={HOME}/%r", "-o", "ControlPersist=600", "-p", str(PORT)]


def there(command, user=USER, **more):
    return subprocess.run([str(c) for c in ["ssh", *ssh_options(), f"{user}@127.0.0.1", command]], **more)


def is_up():
    return there("true", capture_output=True, stdin=subprocess.DEVNULL).returncode == 0


def is_running():
    try:
        os.kill(int((HOME / "pid").read_text()), 0)
        return True
    except (OSError, ValueError):
        return False


def make_disk():
    packed = fetched(f"""{SITE}/VM-IMAGES/{RELEASE}/{SYSTEM.split("/")[1]}/Latest/{IMAGE}.xz""", HOME / f"{IMAGE}.xz")
    image = HOME / IMAGE
    if not image.exists():
        part = HOME / "image.part"
        with open(part, "wb") as out:
            run(["xz", "-dc", packed], stdout=out)
        part.rename(image)
    run(["qemu-img", "create", "-q", "-f", "qcow2", "-b", image, "-F", "qcow2", HOME / "disk.qcow2", "24G"])
    if not (HOME / "key").exists():
        run(["ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "dream-freebsd", "-f", HOME / "key"])
    with tempfile.TemporaryDirectory() as seed:
        seed = pathlib.Path(seed)
        (seed / "meta-data").write_text("instance-id: dream\nlocal-hostname: dream-freebsd\n")
        (seed / "user-data").write_text(FIRST_START.format(user=USER, root=ROOT, key=(HOME / "key.pub").read_text().strip()))
        run(["genisoimage", "-quiet", "-output", HOME / "seed.iso", "-volid", "cidata", "-joliet", "-rock", seed / "user-data", seed / "meta-data"])


def start():
    firmware = ["-bios", "/usr/share/qemu-efi-aarch64/QEMU_EFI.fd"] if ON_ARM else []
    run([f"qemu-system-{ARCH}", "-machine", "virt,accel=kvm:tcg" if ON_ARM else "q35,accel=kvm:tcg", *firmware, "-cpu", "neoverse-n1" if ON_ARM else "max", "-smp", CORES, "-m", MEMORY, "-display", "none", "-daemonize",
         "-serial", f"file:{HOME}/console", "-pidfile", HOME / "pid", "-drive", f"file={HOME}/disk.qcow2,if=virtio,cache=unsafe,discard=unmap",
         "-drive", f"file={HOME}/seed.iso,{'if=virtio,format=raw' if ON_ARM else 'media=cdrom'},readonly=on", "-netdev", f"user,id=n,hostfwd=tcp:127.0.0.1:{PORT}-:22",
         "-device", "virtio-net-pci,netdev=n", "-device", "virtio-rng-pci"])


def up():
    if is_up():
        return
    HOME.mkdir(parents=True, exist_ok=True)
    if not (HOME / "disk.qcow2").exists():
        make_disk()
    if not is_running():
        start()
    for _ in range(600 if ON_ARM else 120):
        if is_up():
            return
        time.sleep(2)
    sys.exit(f"the machine does not answer; its console is in {HOME}/console")


def down():
    there("shutdown -p now", user="root", capture_output=True)
    for _ in range(120):
        if not is_running():
            return
        time.sleep(1)
    sys.exit("the machine does not end")


def system_files():
    files = HOME / "system"
    if not files.exists():
        packed = fetched(f"{SITE}/{SYSTEM}/{RELEASE}/base.txz", HOME / "base.txz")
        part = HOME / "system.part"
        shutil.rmtree(part, ignore_errors=True)
        part.mkdir()
        run(["tar", "-xJf", packed, "-C", part, "./lib", "./usr/lib", "./usr/include"])
        part.rename(files)
    linker = HOME / "freebsd-clang"
    linker.write_text(f'#!/bin/sh\nexec clang --target=x86_64-unknown-freebsd15 --sysroot={files} -fuse-ld=lld "$@"\n')
    linker.chmod(0o755)
    return linker


def built(arguments):
    environment = {**os.environ, "CARGO_TARGET_X86_64_UNKNOWN_FREEBSD_LINKER": str(system_files())}
    command = ["cargo", "test", "--no-run", "--workspace", "--lib", "--bins", "--tests", "--target", TARGET, "--message-format=json-render-diagnostics", *arguments]
    made = run(command, cwd=ROOT, env=environment, stdout=subprocess.PIPE, text=True).stdout
    programs, tests = [], []
    for line in made.splitlines():
        artifact = json.loads(line)
        if artifact.get("reason") != "compiler-artifact" or not artifact.get("executable"):
            continue
        file = pathlib.Path(artifact["executable"])
        if artifact["profile"]["test"]:
            tests.append((artifact["target"]["name"], pathlib.Path(artifact["manifest_path"]).parent, file))
        else:
            programs.append(file)
    return programs, tests


def send(programs):
    there(f"mkdir -p {shlex.quote(str(ROOT))} && chown {USER}:{USER} {shlex.quote(str(ROOT))}", user="root", check=True)
    there_now = there(f"cd {shlex.quote(str(ROOT))} && find target -type f -exec stat -f '%N %z %m' {{}} +", capture_output=True, text=True).stdout.splitlines()
    facts = lambda name: f"{name} {(s := (ROOT / name).stat()).st_size} {int(s.st_mtime)}"
    listed = SHARED + [n for n in (str(p.relative_to(ROOT)) for p in programs) if facts(n) not in there_now]
    folders = sorted({str(pathlib.Path(f).parent) for f in listed} | {f"target/{TARGET}/tmp"})
    pack = subprocess.Popen(["tar", "-C", str(ROOT), "--exclude=target/debug", "--exclude=target/release", "--exclude=.dream", "-cf", "-", *listed], stdout=subprocess.PIPE)
    there(f"cd {shlex.quote(str(ROOT))} && rm -rf {' '.join(SHARED)} && mkdir -p {' '.join(map(shlex.quote, folders))} && tar -xf -", stdin=pack.stdout, check=True)
    if pack.wait() != 0:
        sys.exit("the files could not be packed")


def bring_tools():
    if there(" && ".join(f"test -e /usr/local/{t}" for t in TOOLS), stdout=subprocess.DEVNULL).returncode != 0:
        there(f"env ASSUME_ALWAYS_YES=yes PKG_RWHICH_DATABASE=no pkg install -y {' '.join(TOOLS.values())}", user="root", check=True, stdout=subprocess.DEVNULL)


def prepare_std(dream):
    first = f"cd /tmp && echo 'fn main() {{}}' > first.dream && DREAM_WAITS_FOR_STD=1 {shlex.quote(str(dream))} check first.dream && test -s {shlex.quote(str(dream))}.std"
    if there(first).returncode != 0:
        sys.exit("the compiler does not lay std aside")


def suite(arguments, only, threads):
    up()
    bring_tools()
    programs, tests = built(arguments)
    tests = [t for t in tests if not only or any(o in f"{t[1].name}/{t[0]}" for o in only)]
    for test in [t for t in tests if t[1].name in NEED_RUST]:
        tests.remove(test)
        print(f"SKIPPED {test[1].name}/{test[0]}: it asks for rustc, which the machine does not have", flush=True)
    send(programs + [t[2] for t in tests])
    prepare_std(next(p for p in programs if p.name == "dream"))

    def one(test, threads):
        name, folder, file = test
        start = time.time()
        line = f"cd {shlex.quote(str(folder))} && {SURROUNDINGS} RUST_TEST_THREADS={threads} RUST_BACKTRACE=0 timeout {LIMIT} {shlex.quote(str(file))} 2>&1"
        done = there(line, capture_output=True, text=True, errors="replace", stdin=subprocess.DEVNULL)
        verdict = "passed" if done.returncode == 0 else "FAILED"
        counted = next((l for l in reversed(done.stdout.splitlines()) if l.startswith("test result")), "no result")
        print(f"{verdict} {folder.name}/{name} in {time.time() - start:.1f} s: {counted}", flush=True)
        return done.returncode == 0 or (print(done.stdout, flush=True), False)[1]

    beside = [t for t in tests if t[0] not in ALONE]
    with concurrent.futures.ThreadPoolExecutor(2) as pool:
        right = list(pool.map(lambda t: one(t, threads), beside))
    right += [one(t, CORES) for t in tests if t[0] in ALONE]
    print(f"{sum(right)} of {len(right)} test programs passed on FreeBSD {RELEASE}")
    return all(right)


def expected(text):
    want = {"exit": 0, "args": "", "stdin": "", "stdout": None, "stderr": []}
    if not text.startswith("== "):
        return {**want, "stdout": text}
    for section in text[3:].split("\n== "):
        head, _, body = section.partition("\n")
        key, _, value = head.partition(" ")
        if key in ("stdin", "stdout"):
            want[key] = body
        elif key == "stderr":
            want[key].append(value)
        else:
            want[key] = int(value) if key == "exit" else value
    return want


def programs(dream, only, threads):
    up()
    bring_tools()
    found = [("test", p) for d in ("std", "tests/std", "packages", "tests/packages") for p in sorted((ROOT / d).rglob("?*.dream"))]
    found += [("build", p) for d in ("tests/run", "tests/programs", "examples") for p in sorted((ROOT / d).rglob("*.dream")) if p.with_suffix(".expect").exists()]
    found = [(what, p.relative_to(ROOT), mode) for what, p in found for mode in ("--debug", "--release")]
    found = [c for c in found if not only or any(o in str(c[1]) for o in only)]
    out = ROOT / "target/tmp" / f"{ARCH}-freebsd"
    out.mkdir(parents=True, exist_ok=True)
    send([])
    place = "/tmp/programs"
    there(f"mkdir -p {place}", check=True)

    def one(case):
        what, source, mode = case
        file = out / f"{str(source).replace('/', '-')}{mode}"
        file.unlink(missing_ok=True)
        command = [dream, what, *(["--no-run"] if what == "test" else []), f"--target={ARCH}-freebsd", mode, str(source), "-o", str(file)]
        built = subprocess.run(command, cwd=ROOT, capture_output=True, text=True, errors="replace")
        if built.returncode:
            return case, "is not built\n" + built.stderr
        if not file.exists():
            return case, None
        with open(file, "rb") as code:
            there(f"cat > {place}/{file.name} && chmod +x {place}/{file.name}", stdin=code, check=True)
        file.unlink()
        want = expected((ROOT / source).with_suffix(".expect").read_text()) if what == "build" else {"exit": 0, "args": "", "stdin": "", "stdout": None, "stderr": []}
        line = f"cd {shlex.quote(str(ROOT))} && {SURROUNDINGS} NO_COLOR=1 timeout {LIMIT} {place}/{file.name} {want['args']}; status=$?; rm {place}/{file.name}; exit $status"
        ran = there(line, input=want["stdin"], capture_output=True, text=True, errors="replace")
        right = ran.returncode == want["exit"] and want["stdout"] in (None, ran.stdout) and all(s in ran.stderr for s in want["stderr"])
        return case, None if right else f"exit status {ran.returncode}\n{ran.stdout[-3000:]}{ran.stderr[-3000:]}"

    wrong = 0
    with concurrent.futures.ThreadPoolExecutor(threads) as pool:
        for (_, source, mode), why in pool.map(one, found):
            if why:
                wrong += 1
                print(f"FAILED {source} {mode}: {why}", flush=True)
    print(f"{len(found) - wrong} of {len(found)} programs are right on FreeBSD {RELEASE} for {ARCH}")
    return wrong == 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("what", choices=["up", "down", "run", "suite", "programs"])
    parser.add_argument("--threads", type=int, default=max(1, CORES // 2))
    parser.add_argument("--profile", default="dev")
    parser.add_argument("--arm", action="store_true")
    parser.add_argument("--dream", default=str(ROOT / "target/debug/dream"))
    parser.add_argument("rest", nargs=argparse.REMAINDER)
    o = parser.parse_args()
    if o.what in ("suite", "programs") and any(n.startswith("-") for n in o.rest):
        parser.error("options stand before the command")
    if o.what == "up":
        up()
    elif o.what == "down":
        down()
    elif o.what == "run":
        up()
        sys.exit(there(" ".join(o.rest)).returncode)
    elif o.what == "programs":
        sys.exit(not programs(o.dream, o.rest, o.threads))
    elif not suite(["--profile", o.profile], o.rest, o.threads):
        sys.exit(1)


main()
