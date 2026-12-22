struct Bad {
    at: u64,
}
enum Fault {
    Zero(u64),
    Big(u64),
}
#[inline(never)]
fn leaf(x: u64) -> Result<u64, Bad> {
    if x == 0x1234567 {
        return Err(Bad { at: x });
    }
    Ok(x.wrapping_mul(0x9E3779B97F4A7C15))
}
#[inline(never)]
fn mid(x: u64) -> Result<u64, Bad> {
    let a = leaf(x)?;
    let b = leaf(a ^ 1)?;
    Ok(a.wrapping_add(b))
}
#[inline(never)]
fn top(x: u64) -> Result<u64, Bad> {
    Ok(mid(x)? ^ mid(x.wrapping_add(1))?)
}
#[inline(never)]
fn risky(x: u64) -> Result<u64, Fault> {
    if x % 3 == 0 {
        return Err(Fault::Zero(x));
    }
    if x % 3 == 1 {
        return Err(Fault::Big(x));
    }
    Ok(x)
}
#[inline(never)]
fn pass(x: u64) -> Result<u64, Fault> {
    Ok(risky(x)?.wrapping_add(1))
}
fn main() {
    let mut h = 1u64;
    if std::env::args().count() > 1 {
        for i in 0..200_000_000u64 {
            h = h.wrapping_add(match pass(i) {
                Ok(v) => v,
                Err(Fault::Zero(v)) => v,
                Err(Fault::Big(v)) => v ^ 1,
            })
        }
    } else {
        for _ in 0..50_000_000u64 {
            h = match top(h) {
                Ok(v) => v,
                Err(b) => b.at,
            }
        }
    }
    println!("{h}");
}
