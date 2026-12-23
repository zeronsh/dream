enum Expr { Num(i64), Add(Box<Expr>, Box<Expr>), Mul(Box<Expr>, Box<Expr>), Neg(Box<Expr>) }
use Expr::*;
fn eval(e: &Expr) -> i64 {
    match e { Num(n) => *n, Add(a, b) => eval(a).wrapping_add(eval(b)), Mul(a, b) => eval(a).wrapping_mul(eval(b)), Neg(a) => eval(a).wrapping_neg() }
}
fn simpler(e: Expr) -> Expr {
    match e {
        Mul(a, b) => match (simpler(*a), simpler(*b)) { (Num(x), Num(y)) => Num(x.wrapping_mul(y)), (a, b) => Mul(Box::new(a), Box::new(b)) },
        Add(a, b) => Add(Box::new(simpler(*a)), Box::new(simpler(*b))),
        Neg(a) => match simpler(*a) { Neg(b) => *b, a => Neg(Box::new(a)) },
        n => n,
    }
}
fn build(d: usize) -> Expr { if d == 0 { Num(3) } else { Add(Box::new(Mul(Box::new(build(d - 1)), Box::new(Num(2)))), Box::new(Neg(Box::new(build(d - 1))))) } }
fn main() {
    let mut s = 0i64;
    for _ in 0..20 { let e = build(14); s = s.wrapping_add(eval(&e)); let e = simpler(e); s = s.wrapping_add(eval(&e)); }
    println!("{s}");
}
