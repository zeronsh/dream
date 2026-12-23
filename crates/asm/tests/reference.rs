use dream_asm::{Arch, File, Operand, Reg, Template, Touches};
use std::process::Command;

fn tool(name: &str) -> bool {
    Command::new(name).arg("--version").output().is_ok_and(|o| o.status.success())
}

fn template(arch: Arch, text: &str) -> Template {
    Template { arch, touches: Touches::Everything, stack: 0, operands: vec![], changes: vec![], consts: vec![], text: text.into() }
}

fn by_the_system(arch: Arch, lines: &[String]) -> Vec<Vec<u8>> {
    let (assembler, copy, head) = match arch {
        Arch::X64 => ("as", "objcopy", ".intel_syntax noprefix\n"),
        Arch::A64 => ("aarch64-linux-gnu-as", "aarch64-linux-gnu-objcopy", ".arch armv8.9-a+sha3+sm4+bf16+i8mm+memtag+fp16+fp16fml+dotprod+crypto+lse+mops+rng\n"),
    };
    let dir = std::env::temp_dir().join(format!("dream-asm-{}-{}-{:?}", arch.name(), std::process::id(), std::thread::current().id()));
    std::fs::create_dir_all(&dir).unwrap();
    let (s, o, b, l) = (dir.join("a.s"), dir.join("a.o"), dir.join("a.bin"), dir.join("a.l"));
    let mut text = head.to_string();
    for (k, line) in lines.iter().enumerate() {
        text += &format!("x{k}y:\n{line}\n");
    }
    std::fs::write(&s, text).unwrap();
    let out = Command::new(assembler).arg("-o").arg(&o).arg(&s).output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{}", said.lines().take(12).collect::<Vec<_>>().join("\n"));
    assert!(Command::new(copy).args(["-O", "binary", "-j", ".text"]).arg(&o).arg(&b).status().unwrap().success());
    let nm = if arch == Arch::X64 { "nm" } else { "aarch64-linux-gnu-nm" };
    let names = Command::new(nm).arg(&o).output().unwrap();
    let mut at = vec![0usize; lines.len()];
    for n in String::from_utf8_lossy(&names.stdout).lines() {
        let p: Vec<&str> = n.split_whitespace().collect();
        if let Some(k) = p[2].strip_prefix('x').and_then(|p| p.strip_suffix('y')).and_then(|p| p.parse::<usize>().ok()) {
            at[k] = usize::from_str_radix(p[0], 16).unwrap();
        }
    }
    let bytes = std::fs::read(&b).unwrap();
    let _ = std::fs::remove_file(l);
    std::fs::remove_dir_all(&dir).unwrap();
    (0..lines.len()).map(|k| bytes[at[k]..at.get(k + 1).copied().unwrap_or(bytes.len())].to_vec()).collect()
}

fn read_back(arch: Arch, codes: &[Vec<u8>]) -> Vec<String> {
    let path = std::env::temp_dir().join(format!("dream-asm-back-{}-{}-{:?}", arch.name(), std::process::id(), std::thread::current().id()));
    codes
        .chunks(1)
        .map(|c| {
            std::fs::write(&path, c.concat()).unwrap();
            let (tool, machine): (&str, &[&str]) = if arch == Arch::X64 { ("objdump", &["-Mintel", "-mi386:x86-64"]) } else { ("aarch64-linux-gnu-objdump", &["-maarch64"]) };
            let o = Command::new(tool).args(["-D", "-b", "binary", "--no-show-raw-insn"]).args(machine).arg(&path).output().unwrap();
            let text = String::from_utf8_lossy(&o.stdout);
            text.lines().skip_while(|l| !l.contains("<.data>")).skip(1).filter_map(|l| l.split_once(':')).map(|l| l.1.split_whitespace().collect::<Vec<_>>().join(" ")).collect::<Vec<_>>().join("\n")
        })
        .collect()
}

struct Dice(u64);
impl Dice {
    fn roll(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) as usize % n
    }
    fn one<T: Copy>(&mut self, of: &[T]) -> T {
        of[self.roll(of.len())]
    }
}

fn compare(arch: Arch, lines: Vec<String>) {
    let mut ours = vec![];
    let mut kept = vec![];
    let mut refused = vec![];
    for l in lines {
        match template(arch, &l).encode(&[]) {
            Ok(b) => {
                ours.push(b);
                kept.push(l);
            }
            Err(e) => refused.push(format!("{l}: {}", e.message)),
        }
    }
    assert!(refused.is_empty(), "{} refused of {}:\n{}", refused.len(), refused.len() + kept.len(), refused.iter().step_by(refused.len() / 40 + 1).cloned().collect::<Vec<_>>().join("\n"));
    let theirs = by_the_system(arch, &kept);
    let same = |k: usize| {
        let mut both = read_back(arch, &[ours[k].clone(), theirs[k].clone()]).into_iter().map(|l| {
            let (name, operands) = l.split_once(' ').unwrap_or((&l, ""));
            let mut operands: Vec<&str> = operands.split(',').collect();
            if name == "xchg" {
                operands.sort();
            }
            format!("{name} {operands:?}")
        });
        both.next() == both.next()
    };
    let wrong: Vec<String> = kept.iter().zip(&ours).zip(&theirs).enumerate().filter(|(k, ((_, a), b))| *a != *b && !same(*k)).map(|(_, ((l, a), b))| format!("{l}: {a:02x?} and not {b:02x?}")).collect();
    assert!(wrong.is_empty(), "{} of {} differ:\n{}", wrong.len(), kept.len(), wrong.iter().step_by(wrong.len() / 60 + 1).cloned().collect::<Vec<_>>().join("\n"));
}

#[test]
fn every_form_of_x64_is_what_as_writes() {
    if !tool("as") {
        return;
    }
    let mut d = Dice(0x9e37_79b9_7f4a_7c15);
    let general = |d: &mut Dice, size: &str| {
        let n = d.roll(16);
        let old = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"];
        let low = ["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil"];
        match (size, n) {
            ("b", 0..8) => low[n].to_string(),
            ("w", 0..8) => old[n].to_string(),
            ("d", 0..8) => format!("e{}", old[n]),
            ("q", 0..8) => format!("r{}", old[n]),
            ("q", _) => format!("r{n}"),
            _ => format!("r{n}{size}"),
        }
    };
    let mut lines = vec![];
    for line in include_str!("../src/x64.table").lines() {
        let (name, forms) = line.split_once(' ').unwrap();
        if matches!(name, "ret" | "retf" | "iretq" | "iretd" | "iret" | "sysretq" | "sysretl" | "sysexit" | "retfq" | "std" | "jmp" | "call" | "sysret" | "retfw" | "retw" | "lret" | "xbegin") {
            continue;
        }
        for form in forms.split(' ').filter(|f| !f.starts_with('R')) {
            let mut p = form.split('.');
            let (head, roles, shapes, more) = (p.next().unwrap(), p.next().unwrap(), p.next().unwrap(), p.next().unwrap_or(""));
            let evex = head.starts_with('E');
            let most = if evex { 32 } else { 16 };
            for _ in 0..3 {
                let mut args = vec![];
                let mut has_memory = false;
                let mut own = vec![];
                let mut size_of_last = 0;
                for (role, s) in roles.chars().zip(shapes.split(',')) {
                    let alternatives: Vec<&str> = s.split('|').collect();
                    let s = d.one(&alternatives);
                    let vector = |d: &mut Dice, own: &mut Vec<usize>| {
                        let mut n = d.roll(most);
                        while own.contains(&n) {
                            n = d.roll(most);
                        }
                        own.push(n);
                        n
                    };
                    let mem = |d: &mut Dice, index: String| {
                        let base = general(d, "q");
                        let index = if index.is_empty() {
                            let i = general(d, "q");
                            if i == "rsp" { "r9".to_string() } else { i }
                        } else {
                            index
                        };
                        let by = d.one(&[1, 2, 4, 8]);
                        let far = d.one(&[0i64, 8, 64, -128, 256, 127, 4096, -1024, 1, 0x123456]);
                        let far = if far == 0 { String::new() } else { format!("{far:+}") };
                        match (d.roll(4), index.starts_with(['x', 'y', 'z'])) {
                            (0, false) => format!("[{base}{far}]"),
                            (1, false) => format!("[{index}*8{far}]"),
                            _ => format!("[{base}+{index}*{by}{far}]"),
                        }
                    };
                    args.push(match s {
                        "x" | "y" | "z" => {
                            size_of_last = 16;
                            format!("{s}mm{}", vector(&mut d, &mut own))
                        }
                        "k" => format!("k{}", d.roll(8)),
                        "c" => "cl".into(),
                        "vx" | "vy" | "vz" => {
                            let n = vector(&mut d, &mut own);
                            mem(&mut d, format!("{}mm{n}", &s[1..]))
                        }
                        "b" | "w" | "d" | "q" => general(&mut d, s),
                        _ if s.starts_with('i') => {
                            let bytes = head.as_bytes()[8] - b'0';
                            let _ = role;
                            match bytes {
                                1 => d.roll(if head.ends_with('i') { 16 } else { 128 }).to_string(),
                                2 => (d.roll(32000) + 200).to_string(),
                                4 => (d.roll(1 << 30) + 70000).to_string(),
                                _ => ((d.roll(1 << 30) as u64) << 32 | 5).to_string(),
                            }
                        }
                        _ => {
                            has_memory = true;
                            let bits: u32 = s[1..].parse().unwrap_or(0);
                            let word = match bits {
                                8 => "byte ptr ",
                                16 => "word ptr ",
                                32 => "dword ptr ",
                                64 => "qword ptr ",
                                80 => "tbyte ptr ",
                                128 => "xmmword ptr ",
                                256 => "ymmword ptr ",
                                512 => "zmmword ptr ",
                                _ => "",
                            };
                            format!("{word}{}", mem(&mut d, String::new()))
                        }
                    });
                }
                let _ = size_of_last;
                let digits = more.bytes().take_while(u8::is_ascii_digit).count();
                let scale: u32 = more[..digits].parse().unwrap_or(0);
                let rest = &more[digits..];
                let (element, flags) = match rest.strip_prefix('b') {
                    Some(r) => {
                        let n = r.bytes().take_while(u8::is_ascii_digit).count();
                        (r[..n].parse().unwrap(), &r[n..])
                    }
                    None => (0, rest),
                };
                let mut tail = String::new();
                if flags.contains('K') || flags.contains('k') && d.roll(2) == 0 {
                    let to_memory = args[0].contains('[');
                    args[0] += &format!("{{k{}}}", 1 + d.roll(7));
                    if flags.contains('z') && !to_memory && d.roll(2) == 0 {
                        args[0] += "{z}";
                    }
                }
                if evex && has_memory && element != 0 && d.roll(2) == 0 {
                    let k = args.iter().position(|a| a.contains('[')).unwrap();
                    let at = args[k].find('[').unwrap();
                    let size = if element == 8 { "qword ptr " } else if element == 4 { "dword ptr " } else { "word ptr " };
                    args[k] = format!("{size}{}{{1to{}}}", &args[k][at..], scale / element);
                } else if evex && !has_memory && flags.contains('R') && d.roll(2) == 0 {
                    tail = format!(", {{{}-sae}}", d.one(&["rn", "rd", "ru", "rz"]));
                } else if evex && !has_memory && flags.contains('S') && d.roll(2) == 0 {
                    tail = ", {sae}".into();
                }
                if !tail.is_empty() && shapes.ends_with('i') {
                    let last = args.pop().unwrap();
                    lines.push(format!("{name} {}{tail}, {last}", args.join(", ")));
                } else {
                    lines.push(format!("{name} {}{tail}", args.join(", ")));
                }
            }
        }
    }
    compare(Arch::X64, lines);
}

#[test]
fn every_form_of_arm64_is_what_as_writes() {
    if !tool("aarch64-linux-gnu-as") {
        return;
    }
    let mut d = Dice(0x1234_5678_9abc_def1);
    let mut lines = vec![];
    for line in include_str!("../src/a64.table").lines() {
        let mut forms = line.split('|');
        let name = forms.next().unwrap();
        if matches!(name, "ret" | "br" | "eret" | "retaa" | "retab" | "braa" | "brab" | "braaz" | "brabz") {
            continue;
        }
        for form in forms {
            for _ in 0..4 {
                let mut args: Vec<String> = vec![];
                let mut pair = 0;
                for (k, p) in form.split(' ').skip(1).enumerate() {
                    let number = |d: &mut Dice, rule: &str| -> i64 {
                        if let Some(n) = rule.strip_prefix('=') {
                            return n.parse().unwrap();
                        }
                        let n: Vec<i64> = rule.split(':').take(3).map(|n| n.parse().unwrap()).collect();
                        n[0] + d.roll(((n[1] - n[0]) / n[2].max(1) + 1) as usize) as i64 * n[2]
                    };
                    if let Some(rule) = p.strip_prefix("cc") {
                        let n = number(&mut d, rule);
                        args.push(["eq", "ne", "cs", "cc", "mi", "pl", "vs", "vc", "hi", "ls", "ge", "lt", "gt", "le", "al", "nv"][n as usize].to_string());
                        continue;
                    }
                    if let Some(rule) = p.strip_prefix('#') {
                        let mut rule = rule.to_string();
                        if matches!(name, "bfi" | "bfc" | "bfxil" | "sbfiz" | "sbfx" | "ubfiz" | "ubfx") && args.last().is_some_and(|a| a.starts_with('#')) {
                            let from: i64 = args.last().unwrap()[1..].parse().unwrap();
                            rule = format!("1:{}:1", if args[0].starts_with('x') { 64 } else { 32 } - from);
                        }
                        let rule = &rule;
                        args.push(format!("#{}", number(&mut d, rule)));
                        continue;
                    }
                    let mut f = p.split('@');
                    let (key, _) = (f.next().unwrap(), f.next());
                    let rule = f.next();
                    let mut n = d.roll(if p.contains('l') { 16 } else { 31 });
                    if name.starts_with("casp") && k < 4 {
                        if k % 2 == 0 {
                            pair = d.roll(14) * 2;
                        }
                        n = pair + k % 2;
                    }
                    let mut text = String::new();
                    let bytes = key.as_bytes();
                    let mut at = 0;
                    let mut index = 0;
                    while at < bytes.len() {
                        let c = bytes[at] as char;
                        let begins = at == 0 || !bytes[at - 1].is_ascii_alphanumeric() && bytes[at - 1] != b'.';
                        let alone = bytes.get(at + 1).is_none_or(|c| !c.is_ascii_alphanumeric());
                        text.push(c);
                        if begins && alone && "wxbhsdqv".contains(c) {
                            text += &(if index == 0 || key.starts_with('{') { (n + index) % 32 } else { d.roll(31) }).to_string();
                            index += 1;
                        }
                        at += 1;
                    }
                    if let Some(rule) = rule {
                        let v = number(&mut d, &rule[1..]);
                        if text.ends_with("[]") {
                            text.pop();
                            text += &format!("{v}]");
                        } else {
                            text = text.replace('#', &format!("#{v}"));
                        }
                    }
                    args.push(text);
                }
                lines.push(format!("{name} {}", args.join(", ")).trim().to_string());
            }
        }
    }
    compare(Arch::A64, lines);
}

#[test]
fn what_is_written_by_hand_is_what_as_writes() {
    if tool("aarch64-linux-gnu-as") {
        let mut lines: Vec<String> = include_str!("arm64.lines").lines().map(str::to_string).collect();
        for name in ["and", "orr", "eor", "ands"] {
            for v in [1u64, 0xff, 0xff00, 0x5555_5555, 0x7fff_fffe, 0x8000_0001, 0xf0f0_f0f0, 0xffff_0000] {
                lines.push(format!("{name} w3, w4, #{v:#x}"));
            }
            for v in [1u64, 0x5555_5555_5555_5555, 0xffff_ffff_0000_0000, 0x8000_0000_0000_0001, 0x7f00_7f00_7f00_7f00, 0xffff_ffff_ffff_fffe] {
                lines.push(format!("{name} x3, x4, #{v:#x}"));
            }
        }
        for v in ["1.0", "2.0", "0.5", "-1.0", "31.0", "0.125", "1.9375", "-0.25", "3.5"] {
            for t in ["h1", "s2", "d3", "v4.4h", "v4.8h", "v5.2s", "v5.4s", "v6.2d"] {
                lines.push(format!("fmov {t}, #{v}"));
            }
        }
        compare(Arch::A64, lines);
    }
    if tool("as") {
        compare(Arch::X64, include_str!("x64.lines").lines().map(str::to_string).collect());
    }
}

#[test]
fn numbers_take_the_shortest_form_with_the_same_meaning() {
    let of = |text: &str| template(Arch::X64, text).encode(&[]).unwrap();
    assert_eq!(of("mov rax, 0xffffffff"), of("mov eax, 0xffffffff"));
    assert_eq!(of("mov r9, 0x80000000"), [0x41, 0xb9, 0, 0, 0, 0x80]);
    assert_eq!(of("mov rax, -1"), [0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff]);
    assert_eq!(of("a: dec ecx\njnz a\njmp b\n.byte 1, 2\nb:"), [0xff, 0xc9, 0x75, 0xfc, 0xeb, 2, 1, 2]);
    assert_eq!(of("lea rax, [b]\nb: nop"), [0x48, 0x8d, 0x05, 0, 0, 0, 0, 0x90]);
    assert_eq!(of("lea rax, [b + 8]\nb: nop"), [0x48, 0x8d, 0x05, 8, 0, 0, 0, 0x90]);
    assert_eq!(of("b: cmp dword ptr [b - 4], 7"), [0x83, 0x3d, 0xf5, 0xff, 0xff, 0xff, 7]);
    assert_eq!(of("sha256rnds2 xmm1, xmm2, xmm0"), of("sha256rnds2 xmm1, xmm2"));
    assert!(template(Arch::X64, "sha256rnds2 xmm1, xmm2, xmm3").encode(&[]).is_err());
    let far = format!("jz b\n{}b:", "nop\n".repeat(200));
    assert_eq!(of(&far)[..6], [0x0f, 0x84, 200, 0, 0, 0]);
    let arm = |text: &str| template(Arch::A64, text).encode(&[]).unwrap();
    assert_eq!(arm("a: subs x1, x1, #1\nb.ne a\ncbz x1, c\nnop\nc:"), [0x21, 4, 0, 0xf1, 0xe1, 0xff, 0xff, 0x54, 0x41, 0, 0, 0xb4, 0x1f, 0x20, 3, 0xd5]);
}

#[test]
fn a_template_comes_back_from_its_name() {
    let o = |name: &str, file, bytes, reg, input, output| Operand { name: name.into(), file, bytes, reg, input, output };
    let t = Template {
        arch: Arch::X64,
        touches: Touches::Reads,
        stack: 32,
        operands: vec![o("low", File::General, 8, Some(Reg::general(0)), true, Some(1)), o("p", File::General, 8, None, true, None), o("v", File::Vector, 16, None, false, Some(0))],
        changes: vec![Reg::general(2), Reg::vector(7)],
        consts: vec![("N".into(), -3)],
        text: "mov rdx, [p + N]\n paddd v, xmm7 | , . ".into(),
    };
    assert_eq!(Template::read(&t.name()), Some(t));
}
