use dream_ast::Ast;
use dream_base::image::{Zone, begin, within};
use dream_base::{FileId, SourceMap};

#[global_allocator]
static HEAP: dream_base::alloc::ThreadHeap = dream_base::alloc::ThreadHeap;

const COPIES: usize = 60;
const MARK: u8 = 0xa5;
const PAGE: usize = 4096;

const RARE: &str = "
struct Pair<T: Copy + Eq, U> where U: Copy, T: Plain { @lang(\"x\") first: T, second: U }
enum Shape { Empty, Round(u32), Flat { a: u32, b: u32 } }
use one.{two, three as four}
trait Named { fn name(self) -> str }
fn rare(f: fn(x: u32, u32) -> u32, all: Vec<Pair<u32, u8>>) -> (u32, u8) {
    let Pair { first: a, second } = all[0]
    let (b, c) = (1, 2)
    while a < 3 invariant a < 9 { match a { 1 | 2 => 3, _ => 4 } }
    let g = |x, y| x + y
    let p = Pair { first: [1, 2, 3], second: \"{a} and {b}\" }
    f(a, x: b)
}
";

fn length_of_all(a: &Ast) -> Vec<(&'static str, usize)> {
    macro_rules! lengths {
        ($($arena:ident)*) => { vec![("tokens", a.tokens.len()), $((stringify!($arena), a.$arena.raw.len())),*] };
    }
    lengths!(items exprs pats tys stmts expr_lists pat_lists ty_lists item_lists segs generic_args generic_params args params fn_ty_params closure_params fields variants field_inits field_pats arms interp attrs wheres loop_specs uses idents)
}

#[test]
fn what_a_thread_uses_again_for_each_file_lies_in_no_image() {
    let unit = [include_str!("../testdata/design.dream"), RARE].concat();
    let mut sources = SourceMap::default();
    let small = sources.add("small.dream", "small", "fn main() {}\n");
    let large = sources.add("large.dream", "large", unit.repeat(COPIES));
    let parse = |id: FileId| dream_parse::parse_whole(id, sources.file(id));
    let expected = std::thread::scope(|s| s.spawn(|| parse(large)).join().unwrap());
    let lengths = length_of_all(&expected.0);
    assert!(sources.file(large).text.len() < 3 << 17, "a larger file has no draft");
    assert!(lengths.iter().all(|(_, n)| *n >= COPIES), "{lengths:?}");

    assert!(begin(), "the places of images are free");
    parse(small);
    within(Zone::Scratch, || {
        let inside = parse(large);
        assert!(inside.0.same_tree(&expected.0) && inside.0.tokens == expected.0.tokens && inside.0.sites == expected.0.sites);
        assert!([inside.0.exprs.raw.as_ptr().cast(), inside.0.sites.as_ptr().cast(), inside.0.root.as_ptr().cast::<u8>()].iter().all(|p| Zone::of(*p) == Zone::Scratch));
        std::mem::forget(inside);
    });
    let left = unsafe { std::slice::from_raw_parts_mut((Zone::Scratch.start() + PAGE) as *mut u8, Zone::Scratch.used() - PAGE) };
    left.fill(MARK);
    for _ in 0..2 {
        let after = parse(large);
        assert!(after.0.same_tree(&expected.0) && after.0.tokens == expected.0.tokens && after.0.sites == expected.0.sites && after.1.len() == expected.1.len());
    }
    let written = left.iter().filter(|b| **b != MARK).count();
    assert_eq!(written, 0, "bytes were written into an image that was left");
}
