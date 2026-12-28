use dream_ast::{Ast, TokenKind};
use dream_base::{Diag, SourceMap};

const SEED_PROGRAMS: &[&str] = &[include_str!("../testdata/design.dream"), include_str!("../testdata/grammar.dream")];
const FRAGMENTS: &[&str] = &[
    "fn", "f", "x", "T", "Some", "struct", "enum", "impl", "trait", "service", "law", "test", "\"s\"", "\"a{x}b\"", "\"{", "}\"", "let", "var", "if", "else", "match", "for", "in", "while", "loop", "catch", "return", "break", "'a", "'a'", "'",
    "move", "mut", "needs", "fails", "requires", "ensures", "invariant", "where", "provide", "defer", "assert", "by", "expect", "quote", "html!", "$", "@derive", "@", "type", "macro", "const", "comptime", "ghost", "use", "as", "is", "implies", "forall",
    "try", "fail", "yield", "pub", "linear", "once", "view", "any", "_", "self", "(", ")", "[", "]", "{", "}", "<", ">", ">>", ">=", "<<", "=", "==", "=>", "->", "..", "..=", ".", ",", ":", ";", "|", "||", "&", "&&", "!", "?", "-", "+", "*", "/", "%",
    "+%", "-|", "*%=", "1", "0x", "0xffu8", "1.5", "1e9", "99999999999999999999", "r#\"", "b\"x\"", "b'", "/*", "*/", "//", "\\", "#", "~", "é", "\u{feff}", "\0", "\n", "\n", "\n", " ", " ",
];

struct Random(u64);
impl Random {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 16
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

fn iterations(default: usize) -> usize {
    std::env::var("FUZZ").ok().and_then(|n| n.parse().ok()).unwrap_or(default)
}

fn check(src: &str) {
    let mut sm = SourceMap::default();
    let id = sm.add("fuzz.dream", "fuzz", src);
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let (ast, diags) = dream_parse::parse_file(id, sm.file(id));
        invariants(src, &ast, &diags, sm.file(id).base);
        for d in &diags {
            d.render(&sm, false);
        }
        for pieces in 2..6 {
            if let Some(joined) = dream_parse::parse_in_pieces(id, sm.file(id), pieces) {
                assert!(diags.is_empty());
                assert!(joined.same_tree(&ast) && joined.tokens == ast.tokens && joined.sites == ast.sites, "{pieces} pieces differ from the whole");
            }
        }
        let (lazy, lazy_diags) = dream_parse::parse_lazily(id, sm.file(id));
        assert!(lazy_diags.len() <= diags.len());
        let mut late = 0;
        for i in lazy.items.ids().filter(|i| dream_parse::is_unparsed(&lazy.items[*i])) {
            late += dream_parse::parse_body(&lazy, i).diags.len();
        }
        assert_eq!(late + lazy_diags.len() == 0, diags.is_empty());
    }));
    if run.is_err() {
        panic!("failed on:\n{src}\n--- {src:?}");
    }
}

fn invariants(src: &str, ast: &Ast, diags: &[Diag], base: u32) {
    let end = base + src.len() as u32;
    let mut at = base;
    assert!(ast.tokens.iter().filter(|t| t.kind.is_open()).all(|t| t.close_index() <= ast.tokens.len()), "a bracket is closed behind the end");
    for t in ast.tokens.iter() {
        assert!(t.lo >= at && t.hi <= end && t.lo <= t.hi, "token {t:?}");
        assert!(src.is_char_boundary((t.lo - base) as usize) && src.is_char_boundary((t.hi - base) as usize));
        at = t.hi;
        if t.kind.is_open() && diags.is_empty() {
            assert_eq!(ast.tokens[t.close_index()].kind, t.kind.closer());
        }
    }
    assert_eq!(ast.tokens.last().unwrap().kind, TokenKind::Eof);
    for d in diags {
        assert!(d.span.lo >= base && d.span.lo <= end && d.span.lo <= d.span.hi, "{d:?}");
    }
    for e in &ast.exprs.raw {
        assert!(e.span.lo >= base && e.span.hi <= end + 1 && e.span.lo <= e.span.hi, "{e:?}");
    }
    let lines = src.lines().count();
    assert!(diags.len() <= 4 * (lines + 4) + ast.tokens.len() / 2, "{} errors in {lines} lines", diags.len());
}

#[test]
fn token_soup() {
    let mut r = Random(0x1234_5678_9abc_def1);
    for _ in 0..iterations(20_000) {
        let n = 1 + r.below(60);
        let spaced = r.below(4) != 0;
        let mut s = String::new();
        if r.below(3) != 0 {
            s.push_str("fn f() {\n");
        }
        for _ in 0..n {
            s.push_str(FRAGMENTS[r.below(FRAGMENTS.len())]);
            if spaced {
                s.push(' ');
            }
        }
        check(&s);
    }
}

fn token_edges(src: &str) -> Vec<(usize, usize)> {
    dream_parse::lexer::lex(src, 0).tokens.iter().map(|t| (t.lo as usize, t.hi as usize)).collect()
}

#[test]
fn mutated_programs() {
    let mut r = Random(0xdead_beef_cafe_f00d);
    let programs: Vec<(&str, Vec<(usize, usize)>)> = SEED_PROGRAMS.iter().map(|p| (*p, token_edges(p))).collect();
    for _ in 0..iterations(1500) {
        let (src, toks) = &programs[r.below(programs.len())];
        let from = r.below(toks.len());
        let to = (from + 20 + r.below(400)).min(toks.len());
        let mut s = String::new();
        let mut at = toks[from].0;
        for &(lo, hi) in &toks[from..to] {
            s.push_str(&src[at..lo]);
            at = hi;
            match r.below(80) {
                0 => {}
                1 => {
                    s.push_str(&src[lo..hi]);
                    s.push_str(&src[lo..hi]);
                }
                2 => {
                    let (a, b) = toks[r.below(toks.len())];
                    s.push_str(&src[a..b]);
                }
                3 => {
                    s.push_str(FRAGMENTS[r.below(FRAGMENTS.len())]);
                    s.push_str(&src[lo..hi]);
                }
                _ => s.push_str(&src[lo..hi]),
            }
        }
        check(&s);
    }
}

#[test]
fn mutated_bytes() {
    let mut r = Random(0x0bad_cafe_0bad_cafe);
    for _ in 0..iterations(1500) {
        let src = SEED_PROGRAMS[r.below(SEED_PROGRAMS.len())];
        let from = r.below(src.len());
        let mut b = src.as_bytes()[from..(from + 1500).min(src.len())].to_vec();
        for _ in 0..1 + r.below(6) {
            let i = r.below(b.len());
            match r.below(3) {
                0 => {
                    b.remove(i);
                }
                1 => b.insert(i, b" \n\"'{}()<>\\/*!$@"[r.below(16)]),
                _ => b[i] = r.next() as u8,
            }
            if b.is_empty() {
                break;
            }
        }
        check(&String::from_utf8_lossy(&b));
    }
}

#[test]
fn deep_nesting_is_an_error() {
    const STACK_OF_A_MAIN_THREAD: usize = 8 << 20;
    std::thread::Builder::new().stack_size(STACK_OF_A_MAIN_THREAD).spawn(nest_deeply).unwrap().join().unwrap();
}

fn nest_deeply() {
    for unit in ["(", "[", "{", "-", "!", "a(", "a[", "if x {", "Vec<", "|x| ", "\"{", "match x { _ => ", "a implies ", "let (", "move ", "P { x: ", "/*", "try ", "fn f() {", "a + (", "x = ", "return ", "loop {", "impl T {"] {
        for head in ["", "fn f() {\n", "type T = ", "const C: u8 = ", "fn f() { let "] {
            check(&format!("{head}{}", unit.repeat(3000)));
        }
    }
}

#[test]
fn long_chains_are_fine() {
    let n = 2000;
    for (unit, tail) in [("a + ", "a"), ("a.", "b"), ("if a { b } else ", "{ c }"), ("f()\n", ""), ("a && ", "a")] {
        let src = format!("fn f() {{\n{}{tail}\n}}", unit.repeat(n));
        let mut sm = SourceMap::default();
        let id = sm.add("t.dream", "t", src);
        assert!(dream_parse::parse_file(id, sm.file(id)).1.is_empty(), "{unit}");
    }
}
