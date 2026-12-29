use dream_base::par::par_map;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn text(o: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr))
}

fn dream(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_dream")).args(args).current_dir(repository()).env("NO_COLOR", "1").output().unwrap()
}

#[test]
fn a_broken_requirement_of_std_stops_the_program() {
    let program = "tests/promises/broken_requirements.dream";
    let cases = std::fs::read_to_string(repository().join(program)).unwrap().lines().filter(|l| l.trim_start().starts_with(|c: char| c.is_ascii_digit())).count();
    assert!(cases > 30);
    for mode in ["--debug", "-O"] {
        let output = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("broken{mode}"));
        let built = dream(&["build", program, mode, "-o", output.to_str().unwrap()]);
        assert!(built.status.success(), "{}", text(&built));
        for case in 0..=cases {
            let ran = Command::new(&output).arg(case.to_string()).output().unwrap();
            let said = text(&ran);
            let right = if case == cases { said == "none left\n" } else { ran.status.code() == Some(101) && said.contains(" requires `") && !said.contains("it went on") };
            assert!(right, "case {case} {mode}: {said}");
        }
    }
}

#[test]
fn pages_that_are_unmapped_in_front_of_others_are_gone_and_the_others_stay() {
    let gone = |what: &str| (false, format!("5\nundefined behaviour: {what}"));
    let wanted = [
        gone("access of 1 bytes at offset 200 to pages that were unmapped, the first 8192 bytes of an allocation"),
        gone("access of 1 bytes at offset 4296 to pages that were unmapped, the first 8192 bytes of an allocation"),
        (true, "5\n0\nall given back\n".to_string()),
        gone("out-of-bounds access: 1 bytes at offset 12488 of a 12288-byte allocation"),
    ];
    let program = Path::new(env!("CARGO_TARGET_TMPDIR")).join("unmapped_in_front.dream");
    std::fs::copy(repository().join("tests/promises/unmapped_in_front.dream"), &program).unwrap();
    for (page, (goes_well, says)) in wanted.iter().enumerate() {
        let mut args = vec!["run", "--interp", "--accept-assume", program.to_str().unwrap(), "--"];
        args.resize(args.len() + page, "one page further");
        let ran = dream(&args);
        assert!(ran.status.success() == *goes_well && text(&ran).contains(says), "page {page}: {}", text(&ran));
    }
}

#[test]
fn a_large_block_that_was_handed_on_is_given_back_in_the_interpreter() {
    let program = repository().join("tests/run/a_function_gives_back_the_large_block_it_was_handed.dream");
    let ran = dream(&["run", "--interp", program.to_str().unwrap()]);
    assert!(ran.status.success(), "{}", text(&ran));
    assert_eq!(String::from_utf8_lossy(&ran.stdout), std::fs::read_to_string(program.with_extension("expect")).unwrap());
}

const MODULES: &[&str] = &[
    "std/address", "std/aes", "std/alloc", "std/big", "std/btree", "std/bytes", "std/calendar", "std/char", "std/checksum", "std/collections", "std/derive", "std/dice", "std/digest", "std/flags", "std/float", "std/fmt", "std/gone", "std/gzip", "std/hash", "std/index", "std/io", "std/iter", "std/json", "std/jsonindex", "std/map", "std/math", "std/mem", "std/modular", "std/num", "std/option", "std/pack", "std/path", "std/places", "std/ptr", "std/rand", "std/range", "std/refs", "std/result", "std/ring", "std/room", "std/rt", "std/seal", "std/simd", "std/slice", "std/sort", "std/space", "std/special", "std/str", "std/string", "std/sync", "std/time", "std/traits", "std/url", "std/vdso", "std/vec", "std/wide",
    "packages/regex/src/regex", "packages/regex/src/regex/glob", "packages/regex/src/regex/patternexact", "packages/regex/src/regex/patternliterals", "packages/regex/src/regex/patternsteps", "packages/regex/src/regex/patternsyntax", "packages/terminal/src/terminal", "packages/walk/src/walk/ignore",
];

const IN_PLACE: &str = "use std.thread.first_block\n\nstruct InPlace {}\n\nimpl InPlace {\n    fn start(mut self, body: once fn()) { body() }\n}\n\nfn threads(body: once fn(mut InPlace)) {\n    var all = InPlace {}\n    body(mut all)\n}\n";

const SHORTER: &[(&str, &[(&str, &str)])] = &[
    ("std/aes", &[("for len in 0..1296usize {", "for len in [0usize, 1, 15, 16, 17, 47, 48, 64, 95, 96, 127, 128, 129, 175, 255, 256, 257, 272, 1295] {")]),
    ("std/alloc", &[("use std.thread.{first_block, threads}\n", IN_PLACE), ("let phase = 8000000usize", "let phase = 400000usize"), ("for turn in 0..turns {\n        seed", "for turn in 0..turns / 3 {\n        seed"), ("for _ in 0..4000 {\n        provide", "for _ in 0..1000 {\n        provide"), ("for _ in 0..3 {\n        provide Alloc = Arena(1.kib)\n        for _ in 0..40", "for _ in 0..1 {\n        provide Alloc = Arena(1.kib)\n        for _ in 0..40"), ("for run in 0..80u64 {", "for run in (0..80u64).step_by(5) {"), ("for round in 0..50usize {\n        let state", "for round in (0..50usize).step_by(7) {\n        let state"), ("for round in 0..20usize {\n        let made", "for round in 0..3usize {\n        let made")]),
    ("std/big", &[
        ("Natural.of(4).pow(1 << 31)", "Natural.of(4).pow(1 << 21)"),
        ("long.bit_length() as u64 == (1 << 32) + 1 && long.trailing_zeros() as u64 == 1 << 32", "long.bit_length() as u64 == (1 << 22) + 1 && long.trailing_zeros() as u64 == 1 << 22"),
    ]),
    ("std/bytes", &[("for size in 0..300usize {", "for size in (0..300usize).step_by(5) {")]),
    ("std/checksum", &[
        ("for wrong in 0..=128u8 {", "for wrong in [0u8, 42, 43, 44, 46, 47, 48, 57, 58, 60, 61, 62, 64, 65, 90, 91, 96, 97, 122, 123, 127, 128] {"),
        ("for wrong in 0..256usize {", "for wrong in [0usize, 42, 43, 44, 46, 47, 48, 57, 58, 61, 64, 65, 90, 91, 96, 97, 122, 123, 127, 128, 255] {"),
        ("for i in 0..1500usize {\n        let n =", "for i in (0..1500usize).step_by(7) {\n        let n ="),
        ("for wrong in 0..128u8 {", "for wrong in [0u8, 47, 48, 57, 58, 64, 65, 70, 71, 96, 97, 102, 103, 127] {"),
        ("let lengths: Vec<usize> = (0..700usize).iter().collect()", "let lengths: Vec<usize> = (0..700usize).step_by(7).collect()"),
    ]),
    ("std/float", &[
        ("for i in 0..60000 {\n        seed ^= seed <<% 13", "for i in 0..12000 {\n        seed ^= seed <<% 13"),
        ("expect at_once > 36000", "expect at_once > 7200"),
        ("\"0\".repeat(1_234_567)", "\"0\".repeat(12_345)"),
        ("25e1234568", "25e12346"),
        ("25e+1234567", "25e+12345"),
        ("25{zeros}e-1234568", "25{zeros}e-12346"),
        ("9007199254740993000000000000000000000e1234583", "9007199254740993000000000000000000000e12361"),
        ("9007199254740993000000000000000000001e1234583", "9007199254740993000000000000000000001e12361"),
        ("for i in 0..60_000 {\n        var parts", "for i in 0..12_000 {\n        var parts"),
        ("for i in 0..20000 {", "for i in 0..5000 {"),
    ]),
    ("std/gzip", &[("for bit in 0..8u32 {\n            provide Alloc", "for bit in [at as u32 % 8, (at as u32 + 4) % 8] {\n            provide Alloc")]),
    ("std/hash", &[("for i in 0..bytes.len {\n        bytes[i] ^= 1", "for i in (0..bytes.len).step_by(11) {\n        bytes[i] ^= 1")]),
    ("std/index", &[("while chosen.len < 2000 {", "while chosen.len < 500 {"), ("while chosen.len < 1500 {", "while chosen.len < 400 {")]),
    ("std/json", &[("for length in 0..=100usize {", "for length in (0..101usize).step_by(5) {"), ("for i in 0..40000 { text", "for i in 0..4000 { text"), ("for i in 0..40000 { expect", "for i in 0..4000 { expect"), ("for round in 0..3000 {", "for round in 0..300 {"), ("right > 1000 && right < 2500", "right > 100 && right < 250")]),
    ("std/jsonindex", &[("for blanks in 0..24usize {", "for blanks in (0..24usize).step_by(5) {")]),
    ("std/map", &[("for i in 0..78_000u64 {", "for i in 0..7_800u64 {"), ("for i in 78_000..156_000u64 {", "for i in 7_800..15_600u64 {"), ("a.len == 156_000 && b.len == 78_000", "a.len == 15_600 && b.len == 7_800")]),
    ("std/rt", &[(
        "for a in 0..=255u8 {\n        for b in 0..=255u8 {",
        "for a in [0u8, 65, 127, 128, 191, 192, 193, 194, 223, 224, 225, 236, 237, 238, 239, 240, 241, 243, 244, 245, 247, 248, 255] {\n        for b in [0u8, 127, 128, 143, 144, 159, 160, 191, 192, 255] {",
    )]),
    ("std/seal", &[("512, 513, 1024, 1500, 4096, 16385\n        ] {\n            var random", "512, 513\n        ] {\n            var random")]),
    ("std/simd", &[("for round in 0..6000usize {", "for round in 0..2000usize {")]),
    ("std/sort", &[
        ("21, 100, 900, 9000] {", "21, 100, 900] {"),
        ("(0..2000u32).iter().map(|i| i * 7919 % 2003)", "(0..200u32).iter().map(|i| i * 7919 % 2003)"),
        ("for n in 1..18usize {\n        for bits", "for n in 1..10usize {\n        for bits"),
        ("for digits in 0..1u32 << 16 {", "for digits in (0..1u32 << 16).step_by(37) {"),
        ("for n in 1..9usize {\n        for kind", "for n in 1..6usize {\n        for kind"),
        ("for n in [0usize, 1, 2, 40, 700, 9000] {", "for n in [0usize, 1, 2, 40, 700] {"),
        ("799, 800, 5000, 70000] {", "799, 800, 2000] {"),
        ("for n in [800usize, 1300, 8191, 8192, 8193, 20000, 70000] {", "for n in [800usize, 8192] {"),
        ("for n in 0..300usize {\n        d ^=", "for n in (0..40usize).iter().chain((40..300usize).step_by(23)) {\n        d ^="),
        ("799, 800, 2000, 9000, 40000] {", "799, 800, 2000] {"),
        ("for n in [63usize, 64, 100, 700, 5000] {", "for n in [63usize, 64, 100, 700] {"),
    ]),
    ("std/str", &[
        ("for size in 0..100usize {\n        var (a, b)", "for size in [0usize, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 47, 64, 65] {\n        var (a, b)"),
        ("for b in 0x70..0xd0usize {", "for b in [0x70usize, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xcf] {"),
        ("for round in 0..1200usize {", "for round in 0..240usize {"),
        ("for round in 0..3000usize {", "for round in 0..600usize {"),
    ]),
    ("packages/regex/src/regex/glob", &[("let count = 20000usize", "let count = 2000usize")]),
    ("packages/regex/src/regex/patternliterals", &[("for _ in 0..60 {", "for _ in 0..12 {"), ("for round in 0..300usize {", "for round in 0..100usize {")]),
];

fn copy(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap().map(|e| e.unwrap().path()) {
        let to = to.join(entry.file_name().unwrap());
        if entry.is_dir() {
            copy(&entry, &to);
        } else {
            std::fs::copy(&entry, &to).unwrap();
        }
    }
}

fn with_shorter_tests() -> PathBuf {
    let copied = Path::new(env!("CARGO_TARGET_TMPDIR")).join("promises");
    let _ = std::fs::remove_dir_all(&copied);
    for folder in ["std", "packages"] {
        copy(&repository().join(folder), &copied.join(folder));
    }
    for (module, changes) in SHORTER {
        assert!(MODULES.contains(module), "{module}");
        let path = copied.join(format!("{module}.dream"));
        let mut source = std::fs::read_to_string(&path).unwrap();
        for (long, short) in *changes {
            assert_eq!(source.matches(long).count(), 1, "{module}: {long}");
            source = source.replace(long, short);
        }
        std::fs::write(&path, source).unwrap();
    }
    copied
}

fn passed(said: &str) -> Option<usize> {
    said.lines().find_map(|l| l.strip_suffix(" passed, 0 failed")?.parse().ok())
}

const EACH_TEST_BY_ITSELF: &[&str] = &["std/alloc"];

fn tests_of(module: &str) -> Vec<String> {
    let source = std::fs::read_to_string(repository().join(format!("{module}.dream"))).unwrap();
    source.lines().filter_map(|l| Some(l.strip_prefix("test \"")?.split_once('"')?.0.to_owned())).collect()
}

#[test]
fn std_does_nothing_undefined_in_its_tests() {
    let copied = with_shorter_tests();
    let tests: Vec<Vec<String>> = MODULES.iter().map(|m| tests_of(m)).collect();
    let (apart, whole): (Vec<usize>, Vec<usize>) = (0..MODULES.len()).partition(|m| EACH_TEST_BY_ITSELF.contains(&MODULES[*m]));
    assert_eq!(apart.len(), EACH_TEST_BY_ITSELF.len());
    let mut runs: Vec<(&str, &[String])> = apart.into_iter().flat_map(|m| tests[m].chunks(1).map(move |t| (MODULES[m], t))).collect();
    runs.extend(whole.into_iter().map(|m| (MODULES[m], &tests[m][..])));
    let wanted = std::env::var("DREAM_TEST").unwrap_or_default();
    runs.retain(|(module, _)| wanted.split(',').any(|part| format!("{module}.dream").contains(part)));
    let wrong = par_map(runs.len(), 1, |i| {
        let (module, tests) = runs[i];
        let root = if SHORTER.iter().any(|(shorter, _)| *shorter == module) { copied.clone() } else { repository() };
        let mut command = Command::new(env!("CARGO_BIN_EXE_dream"));
        command.args(["test", "--interp", &format!("{module}.dream")]).current_dir(root).env("NO_COLOR", "1");
        if EACH_TEST_BY_ITSELF.contains(&module) {
            command.args(tests);
        }
        let ran = command.output().unwrap();
        let said = text(&ran);
        let is_right = !tests.is_empty() && ran.status.success() && passed(&said).is_some_and(|n| n >= tests.len());
        (!is_right).then(|| format!("{module} {}: {said}\n", if tests.len() == 1 { &tests[0] } else { "" }))
    });
    let wrong: String = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{wrong}");
}
