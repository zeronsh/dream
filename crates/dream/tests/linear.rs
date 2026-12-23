use std::fmt::Write;
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

#[path = "common/instructions.rs"]
mod instructions;

type Files = Vec<(String, String)>;

fn many(n: usize, line: impl Fn(usize) -> String) -> String {
    (0..n).fold(String::new(), |mut all, i| {
        all += &line(i);
        all
    })
}

fn main_of(before: &str, body: &str) -> Files {
    vec![("main.dream".into(), format!("{before}\nfn main(args: [str])\n    needs Out\n{{\n    let seed = args.len as u32\n{body}}}\n"))]
}

const NUMBER: &str = "    Out.println(\"{seed}\")\n";

fn long_comment(n: usize) -> Files {
    main_of(&format!("/*{}*/", many(n, |_| "words / and * stars and \"quotes\" {\n".into())), NUMBER)
}
fn line_comments(n: usize) -> Files {
    main_of(&many(n, |i| format!("// line {i} of a long story\n")), NUMBER)
}
fn long_text(n: usize) -> Files {
    main_of("", &format!("{NUMBER}    Out.println(\"{}\")\n", many(n, |i| format!("part {i} \\n and more, "))))
}
fn long_line(n: usize) -> Files {
    main_of("", &format!("    var x = seed; {}\n    Out.println(\"{{x}}\")\n", many(n, |i| format!("x = x +% {i}; "))))
}
fn long_names(n: usize) -> Files {
    let name = |i: usize| format!("{}_{i}", "a_very_long_name_that_goes_on".repeat(20));
    main_of(&many(n, |i| format!("fn {}() -> u32 {{ {i} }}\n", name(i))), &format!("    Out.println(\"{{{}()}}\")\n", name(n - 1)))
}
fn interpolations(n: usize) -> Files {
    main_of("", &many(n, |i| format!("    Out.println(\"{{seed}} is {i} and {{seed +% {i}:x}}\")\n")))
}
fn parts_of_one_text(n: usize) -> Files {
    main_of("", &format!("    Out.println(\"{}\")\n", many(n, |i| format!("{{seed +% {i}}} "))))
}
fn long_sum(n: usize) -> Files {
    main_of("", &format!("    let x = seed{}\n    Out.println(\"{{x}}\")\n", many(n, |i| format!(" +% {i}"))))
}
fn many_tasks(n: usize) -> Files {
    let start = many(n, |i| format!("    let t{i} = Io.spawn(|| {{ {i}u32 }})\n    x = x +% Io.wait(move t{i})\n"));
    vec![("main.dream".into(), format!("fn main()\n    needs Out, Io\n{{\n    var x = 1u32\n{start}    Out.println(\"{{x}}\")\n}}\n"))]
}
fn long_condition(n: usize) -> Files {
    main_of("", &format!("    let x = seed == 9{}\n    Out.println(\"{{x as u32}}\")\n", many(n, |i| format!(" || seed == {}", i * 3 + 11))))
}
fn long_condition_with_a_name(n: usize) -> Files {
    let more = many(n, |i| if i % 2 == 0 { format!(" && v != {i}") } else { format!(" && other(v, {i})") });
    main_of("fn other(a: u32, b: u32) -> bool { a != b }\n", &format!("    let x = Some(seed)\n    if x is Some(v){more} {{ Out.println(\"{{v}}\") }}\n"))
}
fn long_chain(n: usize) -> Files {
    let before = "@derive(Eq)\nstruct Number { v: u32 }\nimpl Number { fn next(self, by: u32) -> Number { Number { v: self.v +% by } } }\n";
    main_of(before, &format!("    let x = Number {{ v: seed }}{}\n    Out.println(\"{{x.v}}\")\n", many(n, |i| format!(".next({i})"))))
}
fn else_ifs(n: usize) -> Files {
    main_of("", &format!("    var x = seed\n    if x == 7 {{ x = 1 }}{}\n    Out.println(\"{{x}}\")\n", many(n, |i| format!(" else if x == {} {{ x = x *% {i} }}", i * 5 + 9))))
}
fn list_of_numbers(n: usize) -> Files {
    main_of(&format!("const LIST: [u32; {n}] = [{}]\n", many(n, |i| format!("{}, ", i * 7))), "    Out.println(\"{LIST[seed as usize % LIST.len]}\")\n")
}
fn local_list(n: usize) -> Files {
    main_of("", &format!("    let list = [{}]\n    Out.println(\"{{list[seed as usize % list.len]}}\")\n", many(n, |i| format!("seed +% {i}, "))))
}
fn small_functions(n: usize) -> Files {
    let calls = many(n, |i| format!("fn f{i}(x: u32) -> u32 {{ x +% {i} }}\n"));
    main_of(&calls, &("    var x = seed\n".to_string() + &many(n, |i| format!("    x = f{i}(x)\n")) + "    Out.println(\"{x}\")\n"))
}
fn call_chain(n: usize) -> Files {
    let functions = many(n, |i| format!("fn f{i}(x: u32) -> u32 {{ f{}(x +% {i}) ^ {i} }}\n", i + 1));
    main_of(&(functions + &format!("fn f{n}(x: u32) -> u32 {{ x }}\n")), "    Out.println(\"{f0(seed)}\")\n")
}
fn constants(n: usize) -> Files {
    let list = many(n, |i| if i == 0 { "const C0: u32 = 1\n".into() } else { format!("const C{i}: u32 = C{} +% {i}\n", i - 1) });
    main_of(&list, &format!("    Out.println(\"{{C{}}}\")\n", n - 1))
}
fn derived_records(n: usize) -> Files {
    let types = many(n, |i| format!("@derive(Eq, Ord, Hash, Debug)\nstruct S{i} {{ a: u32, b: u64, c: bool }}\n"));
    main_of(&types, &many(n, |i| format!("    if (S{i} {{ a: seed, b: 1, c: true }}) == (S{i} {{ a: 1, b: 2, c: false }}) {{ Out.println(\"{i}\") }}\n")))
}
fn fields_of_a_record(n: usize) -> Files {
    let record = format!("@derive(Eq, Debug)\nstruct Big {{\n{}}}\n", many(n, |i| format!("    f{i}: u32 = {i}\n")));
    main_of(&record, "    var b = Big {}\n    b.f1 = seed\n    let c = b\n    if b == c { Out.println(\"{c:?}\") }\n")
}
fn fields_read(n: usize) -> Files {
    let record = format!("struct Big {{\n{}}}\n", many(n, |i| format!("    f{i}: u32 = {i}\n")));
    main_of(&record, &("    var b = Big {}\n".to_string() + &many(n, |i| format!("    b.f{i} = b.f{} +% seed\n", (i * 7 + 1) % n)) + "    Out.println(\"{b.f0}\")\n"))
}
fn variants(n: usize) -> Files {
    let kinds = format!("@derive(Eq, Debug)\nenum Kind {{\n{}}}\n", many(n, |i| if i % 3 == 0 { format!("    V{i}(u32)\n") } else { format!("    V{i}\n") }));
    let arms = many(n, |i| if i % 3 == 0 { format!("        V{i}(x) => x\n") } else { format!("        V{i} => {i}\n") });
    main_of(&(kinds + &format!("fn number(k: Kind) -> u32 {{\n    match k {{\n{arms}    }}\n}}\n")), "    let k = if seed > 4 { Kind.V1 } else { Kind.V0(seed) }\n    Out.println(\"{number(k)} {k:?}\")\n")
}
fn arms_of_numbers(n: usize) -> Files {
    let arms = many(n, |i| format!("        {} => x *% {}\n", i * 3, i + 3));
    main_of(&format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn arms_of_texts(n: usize) -> Files {
    let arms = many(n, |i| format!("        \"word{i}\" => {i}\n"));
    main_of(&format!("fn pick(k: str) -> u32 {{\n    match k {{\n{arms}        _ => 0\n    }}\n}}\n"), "    Out.println(\"{pick(args[0])}\")\n")
}
fn arms_of_texts_alike(n: usize) -> Files {
    let arms = many(n, |i| format!("        \"a word like {:06} others\" | \"{:07}\" => {i}\n", i * 37, i * 3));
    main_of(&format!("fn pick(k: str) -> u32 {{\n    match k {{\n{arms}        _ => 0\n    }}\n}}\n"), "    Out.println(\"{pick(args[0])}\")\n")
}
fn arms_of_ranges(n: usize) -> Files {
    let arms = many(n, |i| format!("        {}..{} => x *% {}\n", i * 5, i * 5 + 1 + i % 5, i + 3));
    main_of(&format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn arms_within_ranges(n: usize) -> Files {
    let arms = many(n, |i| format!("        ..{} => x *% {}\n", i * 5 + 1, i + 3));
    main_of(&format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn arms_with_guards(n: usize) -> Files {
    let arms = many(n, |i| format!("        {} if x > {i} => x *% {}\n", i % 7, i + 3));
    main_of(&format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn guards_between_arms(n: usize) -> Files {
    let arms = many(n, |i| format!("        {i} => {i}\n        _ if half(x +% {i}) is Some(h) => h *% {i}\n"));
    main_of(&format!("fn half(x: u32) -> Option<u32> {{ if x % 1000 == 0 {{ Some(x / 2) }} else {{ None }} }}\nfn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn guards_within_ranges(n: usize) -> Files {
    let arms = many(n, |i| format!("        {}..{} if x & {} == 0 => x *% {i}\n", i, 100000 - i, i % 60 + 1));
    main_of(&format!("fn pick(k: u32, x: u32) -> u32 {{\n    match k {{\n{arms}        _ => x\n    }}\n}}\n"), "    Out.println(\"{pick(seed *% 3, seed)}\")\n")
}
fn arms_of_pairs(n: usize) -> Files {
    let arms = many(n, |i| format!("        ({}, {}) => {i}\n", i / 16, i % 16));
    main_of(&format!("fn pick(a: u32, b: u32) -> u32 {{\n    match (a, b) {{\n{arms}        _ => 0\n    }}\n}}\n"), "    Out.println(\"{pick(seed, seed)}\")\n")
}
fn columns_of_a_match(n: usize) -> Files {
    let list = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    let arms = many(n, |i| format!("        ({}) => {i}\n", list(&|k| if k == i { "true".into() } else { "_".into() })));
    main_of(&format!("fn pick(v: ({})) -> u32 {{\n    match v {{\n{arms}        _ => 0\n    }}\n}}\n", list(&|_| "bool".into())), &format!("    Out.println(\"{{pick(({}))}}\")\n", list(&|k| format!("seed == {k}"))))
}
fn uses_of_the_next_module(n: usize) -> Files {
    let mut files = main_of("use m0.last\n", "    Out.println(\"{last(seed)}\")\n");
    files.extend((0..n).map(|i| (format!("m{i}.dream"), if i + 1 == n { "pub fn last(x: u32) -> u32 { x }\n".into() } else { format!("pub use m{}.last\n", i + 1) })));
    files
}
fn modules(n: usize) -> Files {
    let mut files = main_of(&many(n, |i| format!("use m{i}\n")), &many(n, |i| format!("    Out.println(\"{{m{i}.get(seed)}}\")\n")));
    files.extend((0..n).map(|i| (format!("m{i}.dream"), format!("pub fn get(x: u32) -> u32 {{ helper(x) +% {i} }}\nfn helper(x: u32) -> u32 {{ x }}\n"))));
    files
}
fn locals(n: usize) -> Files {
    main_of("", &("    let a0 = seed\n".to_string() + &many(n, |i| format!("    let a{} = a{i} +% {i}\n", i + 1)) + &format!("    Out.println(\"{{a{n}}}\")\n")))
}
fn shadowed(n: usize) -> Files {
    main_of("", &("    let a = seed\n".to_string() + &many(n, |i| format!("    let a = a +% {i}\n")) + "    Out.println(\"{a}\")\n"))
}
fn inferred_later(n: usize) -> Files {
    main_of("", &("    let a0 = 1\n".to_string() + &many(n, |i| format!("    let a{} = a{i} + 1\n", i + 1)) + &format!("    let last: u16 = a{n}\n    Out.println(\"{{last}}\")\n")))
}
fn blocks_in_a_row(n: usize) -> Files {
    main_of("", &("    var x = seed\n".to_string() + &many(n, |i| format!("    if x & {} != 0 {{ x = x *% {} }}\n", 1 << (i % 20), i * 2 + 3)) + "    Out.println(\"{x}\")\n"))
}
fn loops(n: usize) -> Files {
    main_of("", &("    var x = seed\n".to_string() + &many(n, |i| format!("    for i in 0..seed +% {} {{ x = (x ^ i) *% {} }}\n", i % 9, i * 2 + 3)) + "    Out.println(\"{x}\")\n"))
}
fn live_values(n: usize) -> Files {
    main_of("", &(many(n, |i| format!("    let a{i} = seed *% {} ^ {i}\n", i * 2 + 3)) + "    var x = seed\n" + &many(n, |i| format!("    x = x *% 3 +% a{i}\n")) + "    Out.println(\"{x}\")\n"))
}
fn live_across_branches(n: usize) -> Files {
    let use_it = many(n, |i| format!("    if x & 1 == 0 {{ x = x +% a{i} }} else {{ x = x *% 3 }}\n"));
    main_of("", &(many(n, |i| format!("    let a{i} = seed *% {}\n", i * 2 + 3)) + "    var x = seed\n" + &use_it + "    Out.println(\"{x}\")\n"))
}
fn changed_in_a_loop(n: usize) -> Files {
    let first = many(n, |i| format!("    var a{i} = seed +% {i}\n"));
    let step = many(n, |i| format!("        a{i} = a{i} +% a{}\n", (i + 1) % n));
    main_of("", &format!("{first}    for i in 0..seed {{\n{step}    }}\n    Out.println(\"{{a0}}\")\n"))
}
fn changed_in_branches(n: usize) -> Files {
    let first = many(n, |i| format!("    var a{i} = seed +% {i}\n"));
    let step = many(n, |i| format!("        {i} => a{i} = a{i} +% 1\n"));
    main_of("", &format!("{first}    match seed {{\n{step}        _ => {{}}\n    }}\n    Out.println(\"{{a0}} {{a1}}\")\n"))
}
fn moved_values(n: usize) -> Files {
    let before = "fn eat(move v: Vec<u32>) -> usize { v.len }\nfn work(seed: u32) -> usize\n    needs Alloc\n{\n    var total = 0usize\n";
    let body = many(n, |i| format!("    var v{i}: Vec<u32> = []\n    v{i}.push(seed)\n    total += eat(move v{i})\n"));
    main_of(&format!("{before}{body}    total\n}}\n"), "    provide Alloc = Arena(1.mib)\n    Out.println(\"{work(seed)}\")\n")
}
fn borrowed_parts(n: usize) -> Files {
    let body = many(n, |i| format!("    let p{i} = args[{i} % args.len]\n    if p{i}.len > {i} {{ Out.println(p{i}) }}\n"));
    main_of("", &body)
}
fn checked_indices(n: usize) -> Files {
    main_of("", &("    var xs = [seed; 64]\n".to_string() + &many(n, |i| format!("    xs[(seed +% {i}) as usize % 64] += {i}\n")) + "    Out.println(\"{xs[3]}\")\n"))
}
fn contracts(n: usize) -> Files {
    let one = |i: usize| format!("fn at{i}(xs: [u32], i: usize) -> u32\n    requires i < xs.len\n    ensures result == xs[i]\n{{\n    xs[i]\n}}\n");
    let calls = many(n, |i| format!("    if xs.len > {i} {{ x = x +% at{i}(xs, {i}) }}\n"));
    main_of(&(many(n, one) + "fn all(xs: [u32]) -> u32 {\n    var x = 0u32\n" + &calls + "    x\n}\n"), "    Out.println(\"{all([seed, 2, 3])}\")\n")
}
fn assertions(n: usize) -> Files {
    main_of("", &("    var x = seed as u64\n".to_string() + &many(n, |i| format!("    x = x % {} + 1\n    assert x > 0\n    assert x <= {}\n", i % 90 + 5, i % 90 + 5)) + "    Out.println(\"{x}\")\n"))
}
fn instances(n: usize) -> Files {
    let types = many(n, |i| format!("struct T{i} {{ v: u32 }}\nimpl Get for T{i} {{ fn get(self) -> u32 {{ self.v +% {i} }} }}\n"));
    let generic = "trait Get { fn get(self) -> u32 }\nfn twice<T: Get>(x: T) -> u32 { x.get() +% x.get() }\n";
    main_of(&(generic.to_string() + &types), &("    var x = seed\n".to_string() + &many(n, |i| format!("    x = x +% twice(T{i} {{ v: x }})\n")) + "    Out.println(\"{x}\")\n"))
}
fn nested_type(n: usize) -> Files {
    let types = many(n, |i| if i == 0 { "struct N0 { v: u32 }\n".into() } else { format!("struct N{i} {{ inner: N{}, v: u32 }}\n", i - 1) });
    main_of(&(types + &format!("fn outer(x: N{0}) -> u32 {{ x.v }}\nfn unused(x: N{0}) -> u32 {{ outer(x) }}\n", n - 1)), "    Out.println(\"{seed}\")\n")
}
fn closures(n: usize) -> Files {
    main_of("fn apply(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }\n", &("    var x = seed\n".to_string() + &many(n, |i| format!("    x = apply(|y| y +% {i} +% seed, x)\n")) + "    Out.println(\"{x}\")\n"))
}
fn iterators(n: usize) -> Files {
    main_of("", &("    let xs = [seed, 2, 3, 4]\n    var x = seed\n".to_string() + &many(n, |i| format!("    x = x +% xs.iter().map(|y| y +% {i}).filter(|y| y & 1 == 0).fold(0u32, |a, b| a +% b)\n")) + "    Out.println(\"{x}\")\n"))
}
fn failures(n: usize) -> Files {
    let errors = format!("enum Bad {{\n{}}}\n", many(n, |i| format!("    E{i}\n")));
    let fail = many(n, |i| format!("    if x == {} {{ fail E{i} }}\n", i * 3 + 7));
    let body = "    let x = check(seed) catch { _ => 1 }\n    Out.println(\"{x}\")\n";
    main_of(&format!("{errors}fn check(x: u32) -> u32\n    fails Bad\n{{\n{fail}    x\n}}\n"), body)
}
fn services(n: usize) -> Files {
    let each = many(n, |i| format!("service S{i} {{ fn get{i}() -> u32 }}\nstruct H{i} {{ v: u32 = {i} }}\nimpl S{i} for H{i} {{ fn get{i}(self) -> u32 {{ self.v }} }}\nfn use{i}() -> u32\n    needs S{i}\n{{\n    S{i}.get{i}()\n}}\n"));
    main_of(&each, &("    var x = seed\n".to_string() + &many(n, |i| format!("    if x > {i} {{\n        provide S{i} = H{i} {{ v: x }}\n        x = x +% use{i}()\n    }}\n")) + "    Out.println(\"{x}\")\n"))
}
fn defers(n: usize) -> Files {
    main_of("", &(many(n, |i| format!("    defer Out.println(\"{i}\")\n")) + "    Out.println(\"{seed}\")\n"))
}
fn table_made_early(n: usize) -> Files {
    let make = format!("comptime fn table() -> [u32; {n}] {{\n    var t = [0u32; {n}]\n    for i in 0..{n}usize {{ t[i] = i as u32 *% 2654435761 }}\n    t\n}}\nconst TABLE: [u32; {n}] = comptime table()\n");
    main_of(&make, "    Out.println(\"{TABLE[seed as usize % TABLE.len]}\")\n")
}
fn macro_calls(n: usize) -> Files {
    let before = "macro double(input: Tokens) -> Code\n    fails MacroError\n{\n    let e = Parser(input).expr()?\n    quote { ($e) *% 2 }\n}\n";
    main_of(before, &("    var x = seed\n".to_string() + &many(n, |i| format!("    x = double! {{ x +% {i} }}\n")) + "    Out.println(\"{x}\")\n"))
}
fn one_large_macro_call(n: usize) -> Files {
    let main = main_of("use html.html\n", &format!("    provide Alloc = Arena(1.mib)\n    let page = html! {{ <ul> {} </ul> }}\n    Out.println(page.text)\n", many(n, |i| format!("<li>{{seed}} {i}</li> "))));
    [main, vec![("dream.toml".into(), "[dependencies]\nhtml = \"0.1.0\"\n".into())]].concat()
}
fn tests(n: usize) -> Files {
    main_of(&many(n, |i| format!("test \"case {i}\" {{ expect {i} + 1 == {} }}\n", i + 1)), "    Out.println(\"{seed}\")\n")
}
fn nested_blocks(n: usize) -> Files {
    let open = many(n, |i| format!("    if seed > {i} {{ let b{i} = seed +% {i}; Out.println(\"{{b{i}}}\")\n"));
    main_of("", &format!("{open}{}\n", "}".repeat(n)))
}

fn returns_past_values(n: usize) -> Files {
    let body = many(n, |i| format!("    var v{i}: Vec<u32> = []\n    v{i}.push(seed)\n    if v{i}.len > {i} {{ return {i} }}\n"));
    main_of(&format!("fn work(seed: u32) -> usize\n    needs Alloc\n{{\n{body}    0\n}}\n"), "    provide Alloc = Arena(1.mib)\n    Out.println(\"{work(seed)}\")\n")
}
fn failures_past_values(n: usize) -> Files {
    let body = many(n, |i| format!("    var v{i}: Vec<u32> = []\n    v{i}.push(check(seed +% {i})?)\n"));
    let before = "enum Bad { Zero }\nfn check(x: u32) -> u32\n    fails Bad\n{\n    if x == 7 { fail Zero }\n    x\n}\n";
    main_of(&format!("{before}fn work(seed: u32) -> usize\n    needs Alloc\n    fails Bad\n{{\n{body}    0\n}}\n"), "    provide Alloc = Arena(1.mib)\n    Out.println(\"{work(seed) catch { _ => 1 }}\")\n")
}
fn implementations_alike(n: usize) -> Files {
    let types = many(n, |i| format!("struct T{i} {{ v: u32 }}\nimpl Get for Option<T{i}> {{ fn get(self) -> u32 {{ {i} }} }}\n"));
    main_of(&format!("trait Get {{ fn get(self) -> u32 }}\n{types}"), &many(n, |i| format!("    Out.println(\"{{Some(T{i} {{ v: seed }}).get()}}\")\n")))
}
fn methods_alike(n: usize) -> Files {
    let types = many(n, |i| format!("struct T{i} {{ v: u32 }}\nimpl Box<T{i}> {{ fn get(self) -> u32 {{ {i} }} }}\n"));
    main_of(&format!("struct Box<T> {{ v: T }}\n{types}"), &many(n, |i| format!("    let b = Box {{ v: T{i} {{ v: seed }} }}\n    Out.println(\"{{b.get()}}\")\n")))
}
fn methods_of_one_type(n: usize) -> Files {
    let methods = many(n, |i| format!("    fn m{i}(self, x: u32) -> u32 {{ self.v +% x +% {i} }}\n"));
    main_of(&format!("struct S {{ v: u32 }}\nimpl S {{\n{methods}}}\n"), &("    let s = S { v: seed }\n    var x = seed\n".to_string() + &many(n, |i| format!("    x = s.m{i}(x)\n")) + "    Out.println(\"{x}\")\n"))
}
fn proofs_in_a_chain(n: usize) -> Files {
    let functions = many(n, |i| format!("fn f{i}(x: u32) -> u32\n    requires x < 1000\n    ensures result < 1000\n{{\n    f{}(x / 2)\n}}\n", i + 1));
    main_of(&(functions + &format!("fn f{n}(x: u32) -> u32\n    requires x < 1000\n    ensures result < 1000\n{{\n    x\n}}\n")), "    if seed < 10 { Out.println(\"{f0(seed)}\") }\n")
}
fn calls_in_a_circle(n: usize) -> Files {
    let functions = many(n, |i| format!("fn f{i}(x: u32) -> u32\n    requires x < 1000\n{{\n    if x == 0 {{ 0 }} else {{ f{}(x - 1) }}\n}}\n", (i + 1) % n));
    main_of(&functions, "    if seed < 10 { Out.println(\"{f0(seed)}\") }\n")
}
fn loops_with_proofs(n: usize) -> Files {
    let loops = many(n, |i| format!("    for i in 0..xs.len {{ if xs[i] > {i} {{ total += xs[i] as u64 }} }}\n    assert total >= 0\n"));
    main_of(&format!("fn add(xs: [u32]) -> u64 {{\n    var total = 0u64\n{loops}    total\n}}\n"), "    Out.println(\"{add([seed, 2, 3])}\")\n")
}
fn generic_depth(n: usize) -> Files {
    main_of(&format!("fn deep(x: {}u32{}) -> bool {{ x is None }}\n", "Option<".repeat(n), ">".repeat(n)), "    Out.println(\"{deep(None) as u32}\")\n")
}
fn calls_through_types(n: usize) -> Files {
    let types = many(n, |i| format!("struct W{i}<T> {{ v: T }}\nimpl<T: Get> Get for W{i}<T> {{ fn get(self) -> u32 {{ self.v.get() +% {i} }} }}\n"));
    let value = (0..n).fold("One { v: seed }".to_string(), |v, i| format!("W{i} {{ v: {v} }}"));
    main_of(&format!("trait Get {{ fn get(self) -> u32 }}\nstruct One {{ v: u32 }}\nimpl Get for One {{ fn get(self) -> u32 {{ self.v }} }}\n{types}"), &format!("    let x = {value}\n    Out.println(\"{{x.get()}}\")\n"))
}
fn parameters(n: usize) -> Files {
    let list = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<Vec<_>>().join(", ");
    main_of(&format!("fn sum({}) -> u32 {{ {} }}\n", list(&|i| format!("a{i}: u32")), (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>().join(" +% ")), &format!("    Out.println(\"{{sum({})}}\")\n", list(&|i| format!("seed +% {i}"))))
}
fn nested_loops(n: usize) -> Files {
    main_of("", &format!("    var x = seed\n{}x = x *% 3 +% 1{}\n    Out.println(\"{{x}}\")\n", many(n, |i| format!("    for i{i} in 0..seed {{ x = x ^ i{i}; ")), "}".repeat(n)))
}
fn breaks_out_of_a_loop(n: usize) -> Files {
    let body = many(n, |i| format!("        if x == {i} {{ break }}\n        if x == {} {{ continue }}\n        x = x *% 3 +% {i}\n", i * 7 + 1));
    main_of("", &format!("    var x = seed\n    loop {{\n{body}        if x > 5 {{ break }}\n    }}\n    Out.println(\"{{x}}\")\n"))
}
fn questions(n: usize) -> Files {
    let body = many(n, |i| format!("    total = total +% part(x +% {i})?\n"));
    main_of(&format!("fn part(x: u32) -> Option<u32> {{ if x == 9 {{ None }} else {{ Some(x) }} }}\nfn all(x: u32) -> Option<u32> {{\n    var total = 0u32\n{body}    Some(total)\n}}\n"), "    Out.println(\"{all(seed).or(0)}\")\n")
}
fn nested_closures(n: usize) -> Files {
    main_of("fn apply(f: fn(u32) -> u32, x: u32) -> u32 { f(x) }\n", &format!("    let r = {}seed{}\n    Out.println(\"{{r}}\")\n", many(n, |i| format!("apply(|a{i}| a{i} +% ")), ", 1)".repeat(n)))
}
fn work_before_the_program_runs(n: usize) -> Files {
    let values = many(n, |i| format!("const V{i}: u32 = comptime power({i} % 7 + 2)\n"));
    let sum = many(n, |i| format!("    x = x +% V{i}\n"));
    main_of(&format!("comptime fn power(n: u32) -> u32 {{\n    var r = 1u32\n    for _ in 0..n {{ r = r *% 3 }}\n    r\n}}\n{values}"), &format!("    var x = seed\n{sum}    Out.println(\"{{x}}\")\n"))
}
fn moved_in_branches(n: usize) -> Files {
    let body = many(n, |i| format!("    var v{i}: Vec<u32> = []\n    v{i}.push(seed)\n    if seed == {i} {{ total += eat(move v{i}) }}\n"));
    main_of(&format!("fn eat(move v: Vec<u32>) -> usize {{ v.len }}\nfn work(seed: u32) -> usize\n    needs Alloc\n{{\n    var total = 0usize\n{body}    total\n}}\n"), "    provide Alloc = Arena(1.mib)\n    Out.println(\"{work(seed)}\")\n")
}
fn borrows_that_wait(n: usize) -> Files {
    let first = many(n, |i| format!("    let p{i} = xs[{i} % xs.len..]\n"));
    let then = many(n, |i| format!("    x = x +% p{i}.len as u32\n"));
    main_of(&format!("fn all(xs: [u32]) -> u32\n    requires xs.len > 0\n{{\n    var x = 0u32\n{first}{then}    x\n}}\n"), "    Out.println(\"{all([seed, 2, 3])}\")\n")
}
fn long_macro_output(n: usize) -> Files {
    let before = format!("macro table(input: Tokens) -> Code\n    fails MacroError\n{{\n    quote {{ [$for i in 0..{n}usize {{ $i, }}] }}\n}}\n");
    main_of(&before, &format!("    let t = table! {{ x }}\n    Out.println(\"{{t[seed as usize % t.len]}}\")\n"))
}

struct Shape {
    make: fn(usize) -> Files,
    name: &'static str,
    size: usize,
}
macro_rules! shapes {
    ($($make:ident $size:literal)*) => { [$(Shape { make: $make, name: stringify!($make), size: $size }),*] };
}
const SHAPES: &[Shape] = &shapes! {
    long_comment 40000 line_comments 160000 long_text 80000 long_line 1000 long_names 200 interpolations 200 parts_of_one_text 300
    long_sum 50 long_condition 50 long_condition_with_a_name 50 long_chain 50 else_ifs 250 list_of_numbers 2000 local_list 1000
    small_functions 500 call_chain 500 constants 100 derived_records 50 fields_of_a_record 200 fields_read 300
    variants 300 arms_of_numbers 800 arms_of_texts 300 arms_of_texts_alike 200 arms_of_ranges 300 arms_within_ranges 300 arms_with_guards 300 guards_between_arms 200 guards_within_ranges 200 arms_of_pairs 400 columns_of_a_match 8 uses_of_the_next_module 50 modules 100
    locals 1000 shadowed 1000 inferred_later 500 blocks_in_a_row 600 loops 200
    live_values 600 live_across_branches 300 changed_in_a_loop 200 changed_in_branches 200 moved_values 150 borrowed_parts 200 checked_indices 300
    contracts 100 assertions 100 instances 200 nested_type 200 closures 200 many_tasks 50 iterators 50 failures 300 services 60 defers 150
    table_made_early 2000 macro_calls 60 one_large_macro_call 50 tests 200 nested_blocks 20
    returns_past_values 80 failures_past_values 80 implementations_alike 150 methods_alike 150 methods_of_one_type 300 proofs_in_a_chain 300 calls_in_a_circle 100 loops_with_proofs 40
    generic_depth 30 calls_through_types 6 parameters 100 nested_loops 12 breaks_out_of_a_loop 200 questions 200 nested_closures 6 work_before_the_program_runs 100
    moved_in_branches 80 borrows_that_wait 150 long_macro_output 500
};

const STEP: usize = 4;
const GROWTH: f64 = 1.15;

#[derive(Clone, Copy)]
struct Cost {
    instructions: u64,
    bytes: u64,
}
struct Compiler {
    path: PathBuf,
    directory: PathBuf,
    keep: bool,
}
impl Compiler {
    fn cost(&self, name: &str, files: Files) -> Result<Cost, String> {
        let directory = self.directory.join(name);
        std::fs::create_dir_all(&directory).unwrap();
        let mut bytes = 0;
        for (file, text) in files {
            bytes += text.len() as u64;
            std::fs::write(directory.join(file), text).unwrap();
        }
        let mut command = Command::new(&self.path);
        command.args(["build", "-j1", "--no-cache", "-o"]).arg(directory.join("program")).arg(directory.join("main.dream")).stdout(Stdio::null()).stderr(File::create(directory.join("log")).unwrap());
        let mut counter = instructions::counter();
        let status = command.status().unwrap();
        if !status.success() {
            let log = std::fs::read_to_string(directory.join("log")).unwrap();
            return Err(log.lines().take(12).collect::<Vec<_>>().join("\n"));
        }
        let mut value = [0; 8];
        counter.as_mut().map_or(Ok(()), |c| c.read_exact(&mut value)).unwrap();
        if !self.keep {
            let _ = std::fs::remove_dir_all(&directory);
        }
        Ok(Cost { instructions: u64::from_le_bytes(value), bytes })
    }
}

#[test]
fn no_shape_of_input_costs_more_than_its_size() {
    let chosen = std::env::var("LINEAR_SHAPE").ok();
    let scale: usize = std::env::var("LINEAR_SCALE").ok().and_then(|s| s.parse().ok()).unwrap_or(1);
    let path = std::env::var_os("LINEAR_DREAM").map_or(Path::new(env!("CARGO_BIN_EXE_dream")).to_owned(), PathBuf::from);
    let keep = std::env::var_os("LINEAR_KEEP").map(PathBuf::from);
    let directory = keep.clone().unwrap_or_else(|| Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("linear-{}", std::process::id())));
    let compiler = Compiler { path, directory, keep: keep.is_some() };
    let nothing = || compiler.cost("nothing", main_of("", NUMBER));
    let nothing = nothing().and_then(|_| nothing()).unwrap();
    let shapes: Vec<&Shape> = SHAPES.iter().filter(|s| chosen.as_ref().is_none_or(|c| s.name.contains(c.as_str()))).collect();
    let next = AtomicUsize::new(0);
    let rows = Mutex::new(vec![]);
    std::thread::scope(|s| {
        for _ in 0..dream_base::system::processors() {
            s.spawn(|| {
                while let Some((i, shape)) = shapes.get(next.fetch_add(1, Ordering::Relaxed)).map(|s| (next.load(Ordering::Relaxed), s)) {
                    let small = shape.size * scale;
                    let costs = [small, small * STEP].map(|n| compiler.cost(&format!("{}-{n}", shape.name), (shape.make)(n)).map(|c| Cost { instructions: c.instructions.saturating_sub(nothing.instructions), bytes: c.bytes - nothing.bytes }));
                    rows.lock().unwrap().push((i, shape, costs));
                }
            });
        }
    });
    let mut rows = rows.into_inner().unwrap();
    rows.sort_by_key(|r| r.0);
    if !compiler.keep {
        let _ = std::fs::remove_dir_all(&compiler.directory);
    }
    let (mut table, mut wrong) = (String::new(), String::new());
    for (_, shape, costs) in rows {
        match costs {
            [Ok(small), Ok(large)] => {
                let per_byte = |c: Cost| c.instructions as f64 / c.bytes as f64;
                let growth = large.instructions as f64 / small.instructions.max(1) as f64 / (large.bytes as f64 / small.bytes as f64).max(STEP as f64);
                let line = format!("{:<26} {:>7} {:>9.2} M {:>9.2} M {:>9.0} {growth:>6.2} x", shape.name, shape.size * scale, small.instructions as f64 / 1e6, large.instructions as f64 / 1e6, per_byte(large));
                writeln!(table, "{line}").unwrap();
                if nothing.instructions > 0 && growth > GROWTH {
                    writeln!(wrong, "{line}").unwrap();
                }
            }
            [a, b] => [a, b].into_iter().filter_map(Result::err).for_each(|e| writeln!(wrong, "{} does not compile\n{e}", shape.name).unwrap()),
        }
    }
    println!("{:<26} {:>7} {:>11} {:>11} {:>9} {:>8}\n{table}", "instructions", "size", "at size", format!("at {STEP} x"), "per byte", "growth");
    assert!(wrong.is_empty(), "a byte of input takes more than {GROWTH} times the instructions in an input {STEP} times as large\n{wrong}");
}
