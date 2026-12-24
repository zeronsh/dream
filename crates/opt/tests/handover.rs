use dream_interp::rings;
use dream_ir::parse::parse_module;
use dream_ir::{FuncDecl, Module, Term};
use dream_opt::{Opts, optimize};

const KEPT: [u8; 5] = [3, 5, 12, 13, 14];

fn opts() -> Opts<'static> {
    Opts { cpu: dream_cpu::Cpu::named("x86-64-v3").unwrap(), ..Opts::default() }
}

fn optimized(text: &str) -> Module {
    let mut m = parse_module(text).unwrap_or_else(|e| panic!("{e}\n{text}"));
    dream_ir::verify::module(&m).unwrap();
    optimize(&mut m, &opts());
    m
}

fn given<'a>(m: &'a Module, name: &str) -> &'a [u8] {
    &m.decls[m.find(name).unwrap()].given
}

fn ring(use_of_even: &str) -> String {
    let body = |name: &str, other: &str| {
        format!(
            "func @{name}(v0: i64, v1: i64, v2: ptr nonnull) -> i64 noinline {{
b0:
  v3 = iconst.i64 1
  v4 = cmp.sle v0, v3
  br v4, b1, b2
b1:
  ret v1
b2:
  v5 = sub v0, v3
  v6 = call @{other}(v5, v1, v2)
  store v6, v2 + 0 align 8
  v7 = call @{other}(v5, v6, v2)
  v8 = add v6, v7
  store v8, v2 + 8 align 8
  ret v8
}}
"
        )
    };
    format!("{}{}{use_of_even}", body("even", "odd"), body("odd", "even"))
}

const MAIN: &str = "func @main(v0: ptr nonnull, v1: i64) -> i64 noinline export {
b0:
  v2 = call @even(v1, v1, v0)
  store v2, v0 + 16 align 8
  ret v2
}
";

#[test]
fn a_parameter_that_is_handed_on_stays_in_one_register() {
    let m = optimized(&ring(MAIN));
    let (even, odd) = (given(&m, "even"), given(&m, "odd"));
    assert!(KEPT.contains(&even[2]), "{even:?}");
    assert_eq!(even[2], odd[2]);
    assert!(even.iter().enumerate().all(|(k, r)| even.iter().skip(k + 1).all(|s| s != r)), "{even:?}");
    assert!(given(&m, "main").is_empty());
}

#[test]
fn a_parameter_that_comes_from_a_result_arrives_where_results_leave() {
    let leaf = |name: &str, op: &str| format!("func @{name}(v0: i64, v1: i64) -> i64 noinline {{\nb0:\n  v2 = load.i64 v3 + 0 align 8\n  v4 = {op} v0, v1\n  v5 = mul v4, v2\n  ret v5\n}}\n").replace("  v2 =", "  v3 = inttoptr.ptr v1\n  v2 =");
    let main = "func @main(v0: i64, v1: i64) -> i64 noinline export {\nb0:\n  v2 = call @first(v0, v1)\n  v3 = call @second(v1, v2)\n  v4 = call @first(v0, v3)\n  v5 = call @second(v0, v4)\n  ret v5\n}\n";
    let m = optimized(&format!("{}{}{main}", leaf("first", "add"), leaf("second", "xor").replace("inttoptr.ptr v1", "inttoptr.ptr v0")));
    const RAX: u8 = 0;
    assert_eq!(given(&m, "second").get(1), Some(&RAX), "{:?}\n{m}", given(&m, "second"));
}

#[test]
fn a_function_whose_address_is_taken_keeps_the_order_of_the_convention() {
    let taken = "sig 0 (i64, i64, ptr) -> i64
func @main(v0: ptr nonnull, v1: i64) -> ptr noinline export {
b0:
  v2 = call @even(v1, v1, v0)
  store v2, v0 + 16 align 8
  v3 = funcaddr @even
  ret v3
}
";
    let (first, rest) = taken.split_once('\n').unwrap();
    let m = optimized(&format!("{first}\n{}", ring(rest)));
    assert!(given(&m, "even").is_empty());
}

#[test]
fn a_tail_call_never_changes_a_register_that_has_to_be_preserved() {
    let mut chosen = 0;
    for seed in 0..600 {
        let mut m = rings::generate(seed).module;
        optimize(&mut m, &opts());
        chosen += m.decls.iter().any(|d| !d.given.is_empty()) as u32;
        for (id, f) in m.bodies.iter_enumerated().filter_map(|(id, f)| Some((id, f.as_ref()?))) {
            for b in f.blocks.iter() {
                let Term::TailCall(dream_ir::Callee::Func(to), args) = b.term else { continue };
                for (k, r) in m.decls[to].given.iter().enumerate().filter(|(_, r)| **r != FuncDecl::BY_ORDER && KEPT.contains(r)) {
                    let own = m.decls[id].given.iter().position(|x| x == r);
                    assert!(own.is_some_and(|own| f.blocks[dream_ir::Function::ENTRY].params[own] == f.vals[args][k]), "seed {seed}\n{m}");
                }
            }
        }
    }
    assert!(chosen > 300, "registers are chosen in {chosen} of 600 programs");
}

#[test]
fn the_choice_does_not_depend_on_the_number_of_threads() {
    for seed in 0..40 {
        let of = |threads: usize| {
            let mut m = rings::generate(seed).module;
            dream_base::par::set_threads(threads);
            optimize(&mut m, &opts());
            m.decls.iter().map(|d| d.given.clone()).collect::<Vec<_>>()
        };
        assert_eq!(of(1), of(8));
    }
}
