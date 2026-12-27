mod common;

use common::cases::*;
use dream_base::par::par_map;
use std::path::Path;

const NODE: &str = include_str!("../src/engine/node.mjs");
const TYPES: [&str; 5] = ["i32", "u64", "i64", "f64", "u8"];
const HEAD: &str = "use std.task.Cancelled\nuse std.sync.Atomic\n\nenum Odd { Odd }\n\nfn say(fuel: Atomic<u32>, at: i32, v: i64)\n    needs Out\n{\n    fuel.add(1)\n    if fuel.load() < 3000 { Out.println(\"{at} {v}\") }\n}\n";

type Env = Vec<(String, &'static str, bool)>;

struct Made {
    state: u64,
    names: usize,
    functions: Vec<(String, Vec<&'static str>, &'static str)>,
    text: String,
}

impl Made {
    fn below(&mut self, n: usize) -> usize {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.state ^ self.state >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ x >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((x ^ x >> 31) % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn of<T: Copy>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())]
    }
    fn name(&mut self) -> String {
        self.names += 1;
        format!("v{}", self.names)
    }
    fn put(&mut self, depth: usize, line: &str) {
        self.text += &format!("{}{line}\n", "    ".repeat(depth));
    }
    fn number(&mut self, ty: &str) -> String {
        match ty {
            "f64" => format!("({}.{})", self.below(100) as i32 - 50, self.of(&[0, 25, 5])),
            "u64" | "u8" => format!("{}{ty}", self.below(200)),
            _ => format!("({}{ty})", self.below(200) as i32 - 100),
        }
    }
    fn value(&mut self, ty: &'static str, env: &Env, depth: usize) -> String {
        let known: Vec<&String> = env.iter().filter(|v| v.1 == ty).map(|v| &v.0).collect();
        if depth == 0 || self.chance(35) {
            return if known.is_empty() || self.chance(20) { self.number(ty) } else { self.of(&known).clone() };
        }
        let from = self.of(&TYPES);
        if ty != "f64" && from != "f64" && from != ty && self.chance(20) {
            return format!("({} as {ty})", self.value(from, env, depth - 1));
        }
        let (a, b) = (self.value(ty, env, depth - 1), self.value(ty, env, depth - 1));
        let op = if ty == "f64" { self.of(&["+", "-", "*"]) } else { self.of(&["+%", "-%", "*%", "^", "&", "|"]) };
        format!("({a} {op} {b})")
    }
    fn test(&mut self, env: &Env) -> String {
        let ty = self.of(&TYPES);
        format!("{} {} {}", self.value(ty, env, 1), self.of(&["<", ">", "<=", "!="]), self.value(ty, env, 1))
    }
    fn wait(&mut self) -> &'static str {
        self.of(&["Io.yield()?", "Io.yield()?", "Io.yield() else {}"])
    }
    fn called(&mut self, env: &Env) -> (String, &'static str) {
        let at = self.below(self.functions.len());
        let (name, params, ret) = self.functions[at].clone();
        let args: Vec<String> = params.iter().map(|ty| self.value(ty, env, 1)).collect();
        (format!("{name}(fuel, {})", args.join(", ")), ret)
    }
    fn inner(&mut self, head: &str, env: &Env, more: Option<(&str, &str)>, depth: usize, room: usize, is_loop: bool, ret: &'static str) {
        self.put(depth, head);
        let mut env = env.clone();
        if let Some((name, first)) = more {
            env.push((name.into(), "i32", false));
            if !first.is_empty() {
                self.put(depth + 1, first);
            }
        }
        self.block(env, depth + 1, room - 1, is_loop, ret);
    }
    fn block(&mut self, mut env: Env, depth: usize, room: usize, is_loop: bool, ret: &'static str) {
        for _ in 0..2 + self.below(4) {
            self.statement(&mut env, depth, room, is_loop, ret);
            if self.chance(35) && !env.is_empty() {
                let (v, ty, _) = env[self.below(env.len())].clone();
                let line = format!("say(fuel, {}, {})", self.below(100), whole(&v, ty));
                self.put(depth, &line);
            }
        }
    }
    fn declared(&mut self, env: &mut Env, depth: usize, ty: &'static str, value: String) {
        let (name, changes) = (self.name(), self.chance(60));
        self.put(depth, &format!("{} {name}: {ty} = {value}", if changes { "var" } else { "let" }));
        env.push((name, ty, changes));
    }
    fn waits(&mut self, depth: usize) {
        let wait = self.wait();
        self.put(depth, wait);
    }
    fn statement(&mut self, env: &mut Env, depth: usize, room: usize, is_loop: bool, ret: &'static str) {
        let changing: Vec<(String, &'static str)> = env.iter().filter(|v| v.2).map(|v| (v.0.clone(), v.1)).collect();
        match self.below(100) {
            0..18 => self.waits(depth),
            18..32 => {
                let ty = self.of(&TYPES);
                let value = self.value(ty, env, 2);
                self.declared(env, depth, ty, value);
            }
            32..48 if !changing.is_empty() => {
                let (name, ty) = changing[self.below(changing.len())].clone();
                let line = format!("{name} = {}", self.value(ty, env, 2));
                self.put(depth, &line);
            }
            48..56 if room > 0 => {
                let head = format!("if {} {{", self.test(env));
                self.inner(&head, env, None, depth, room, is_loop, ret);
                if self.chance(50) {
                    self.inner("} else {", env, None, depth, room, is_loop, ret);
                }
                self.put(depth, "}");
            }
            56..65 if room > 0 => {
                let name = self.name();
                let head = format!("for {name} in 0..{}i32 {{", 1 + self.below(4));
                self.inner(&head, env, Some((&name, "")), depth, room, true, ret);
                self.put(depth, "}");
            }
            65..71 if room > 0 => {
                let name = self.name();
                self.put(depth, &format!("var {name} = 0i32"));
                let head = format!("while {name} < {} {{", 1 + self.below(4));
                self.inner(&head, env, Some((&name, &format!("{name} += 1"))), depth, room, true, ret);
                self.put(depth, "}");
            }
            71..74 if is_loop => {
                let line = format!("if {} {{ {} }}", self.test(env), self.of(&["break", "continue"]));
                self.put(depth, &line);
            }
            74..77 => {
                let line = format!("if {} {{ return {} }}", self.test(env), self.value(ret, env, 2));
                self.put(depth, &line);
            }
            77..79 => {
                let line = format!("if {} && fuel.load() % 7 == 3 {{ fail Odd.Odd }}", self.test(env));
                self.put(depth, &line);
            }
            79..81 => {
                let line = format!("defer say(fuel, 7, {} as i64)", self.value("i32", env, 1));
                self.put(depth, &line);
            }
            81..85 => {
                let (name, items) = (self.name(), [0; 3].map(|_| self.value("i64", env, 1)).join(", "));
                self.put(depth, &format!("var {name} = [{items}, 4]"));
                self.waits(depth);
                let line = format!("{name}[({} & 3) as usize] = {}", self.value("i32", env, 1), self.value("i64", env, 1));
                self.put(depth, &line);
                self.waits(depth);
                let value = format!("{name}[({} & 3) as usize] +% {name}[1]", self.value("i32", env, 1));
                self.declared(env, depth, "i64", value);
            }
            85..89 => {
                let (name, first, turns, wait) = (self.name(), self.value("i32", env, 1), 1 + self.below(3), self.wait());
                self.put(depth, &format!("var {name} = \"x{{{first}}}\".to_string()"));
                self.waits(depth);
                self.put(depth, &format!("for _ in 0..{turns} {{ {name}.push_str(\"ab\"); {wait} }}"));
                self.declared(env, depth, "i64", format!("{name}.len as i64"));
            }
            89..91 if room > 0 && !self.functions.is_empty() => {
                self.put(depth, "Io.scope |mut inner| {");
                for _ in 0..1 + self.below(3) {
                    let call = self.called(&vec![]).0;
                    self.put(depth + 1, &format!("inner.spawn || {{ say(fuel, 60, if try {call} is Ok(_) {{ 1 }} else {{ 0 }}) }}"));
                }
                self.put(depth, "}");
            }
            91..94 => {
                let (name, on) = (self.name(), self.value("i32", env, 1));
                let ways = [0; 3].map(|_| (self.wait(), self.value("i64", env, 1)));
                self.put(depth, &format!("let {name}: i64 = match {on} & 3 {{"));
                self.put(depth + 1, &format!("0 => {{ {}; {} }}", ways[0].0, ways[0].1));
                self.put(depth + 1, &format!("1 | 2 => {}", ways[1].1));
                self.put(depth + 1, &format!("_ => {{ {}; {}; {} }}", ways[1].0, ways[2].0, ways[2].1));
                self.put(depth, "}");
                env.push((name, "i64", false));
            }
            _ if !self.functions.is_empty() => {
                let (call, ty) = self.called(env);
                let value = if self.chance(60) { format!("{call}?") } else { format!("({call} else {{ {} }})", self.number(ty)) };
                self.declared(env, depth, ty, value);
            }
            _ => self.waits(depth),
        }
    }
    fn straight(&mut self, count: usize, at: usize) {
        for k in at..at + count {
            let (call, ty) = self.called(&vec![]);
            self.put(1, &format!("match try {call} {{ Ok(v) => say(fuel, {k}, {}), Err(_) => say(fuel, {k}, -1) }}", whole("v", ty)));
        }
    }
}

fn whole(v: &str, ty: &str) -> String {
    if ty == "f64" { format!("{v}.to_bits() as i64") } else { format!("{v} as i64") }
}

fn program(seed: u64) -> String {
    let mut p = Made { state: seed.wrapping_mul(0x2545_f491_4f6c_dd1d), names: 0, functions: vec![], text: HEAD.into() };
    for k in 0..1 + p.below(4) {
        let params: Vec<&'static str> = (0..1 + p.below(4)).map(|_| p.of(&TYPES)).collect();
        let ret = p.of(&TYPES);
        let env: Env = params.iter().enumerate().map(|(i, ty)| (format!("a{i}"), *ty, false)).collect();
        let list: Vec<String> = env.iter().map(|(name, ty, _)| format!("{name}: {ty}")).collect();
        let none = p.number(ret);
        p.text += &format!("\nfn f{k}(fuel: Atomic<u32>, {}) -> {ret}\n    needs Io, Out, Alloc\n    fails Cancelled, Odd\n{{\n    if fuel.load() > 400 {{ return {none} }}\n", list.join(", "));
        p.block(env.clone(), 1, 3, false, ret);
        let last = p.value(ret, &env, 2);
        p.put(1, &last);
        p.text += "}\n";
        p.functions.push((format!("f{k}"), params, ret));
    }
    p.text += "\nfn main()\n    needs Io, Out, Alloc\n{\n    let fuel = Atomic(0u32)\n";
    let straight = p.below(3);
    p.straight(straight, 10);
    p.text += "    Io.scope |mut tasks| {\n";
    for k in 0..2 + p.below(3) {
        let (call, ty) = p.called(&vec![]);
        p.text += &format!("        tasks.spawn || {{\n            match try {call} {{\n                Ok(v) => say(fuel, {k}, {})\n                Err(_) => say(fuel, {k}, -1)\n            }}\n        }}\n", whole("v", ty));
    }
    p.text += "    }\n";
    p.straight(2 - straight, 20);
    p.text + "}\n"
}

fn built(source: &Path, how: &[&str]) -> Result<std::path::PathBuf, String> {
    let output = source.with_extension(how.concat().replace(['-', '='], "_"));
    let ran = compiler(&[&["build", source.to_str().unwrap(), "--no-cache", "-o", output.to_str().unwrap()], how].concat());
    if ran.exit == 0 { Ok(output) } else { Err(format!("{} {how:?}: does not compile\n{}", source.display(), ran.stderr)) }
}

#[test]
fn programs_that_wait_anywhere_do_the_same_on_wasm() {
    let number = |name: &str, default| std::env::var(name).map_or(default, |s| s.parse::<u64>().unwrap());
    let (first, count) = (number("DREAM_FUZZ_FROM", 0), number("DREAM_FUZZ", 48));
    let folder = scratch().join("waiting");
    std::fs::create_dir_all(&folder).unwrap();
    let ended = par_map(count as usize, 1, |i| {
        let seed = first + i as u64;
        let source = folder.join(format!("waits{seed}.dream"));
        std::fs::write(&source, program(seed)).unwrap();
        let ran = |e: Ran| (e.exit != 0, e.stdout);
        let native = built(&source, &["--debug"])?;
        let expected = ran(execute(&native, &[], ""));
        std::fs::remove_file(&native).unwrap();
        for system in ["web", "wasi"] {
            let mode = if (seed % 2 == 0) == (system == "web") { "--release" } else { "--debug" };
            let made = built(&source, &[mode, &format!("--target=wasm32-{system}")])?;
            let found = ran(execute(Path::new("node"), &["--stack-size=3900", "--no-warnings", "--input-type=module", "-e", NODE, "--", made.to_str().unwrap()], ""));
            std::fs::remove_file(&made).unwrap();
            if found != expected {
                return Err(format!("{} on {system} {mode} differs from what it does here", source.display()));
            }
        }
        std::fs::remove_file(&source).unwrap();
        Ok(expected.1.len() > 50)
    });
    let wrong: Vec<&String> = ended.iter().filter_map(|e: &Result<bool, String>| e.as_ref().err()).collect();
    assert!(wrong.is_empty(), "{} of {count} programs differ\n{}", wrong.len(), wrong[0]);
    let telling = ended.iter().filter(|e| matches!(e, Ok(true))).count() as u64;
    assert!(telling * 2 > count, "only {telling} of {count} programs say much");
}
