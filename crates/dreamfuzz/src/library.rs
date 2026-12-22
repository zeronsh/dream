use crate::model::eval::{arithmetic, int_of};
use crate::model::tree::{BinOp, Std, Ty};
use crate::model::value::Value;
use dream_ir::TrapCode;

fn usize(n: usize) -> Value {
    Value::Int(n as i128)
}

fn pow(ty: &Ty, base: i128, exponent: i128) -> Result<i128, TrapCode> {
    let t = int_of(ty);
    let (mut base, mut left, mut product) = (base, exponent, 1);
    while left > 0 {
        if left & 1 == 1 {
            product = arithmetic(BinOp::Mul, t, product, base)?;
        }
        left >>= 1;
        if left > 0 {
            base = arithmetic(BinOp::Mul, t, base, base)?;
        }
    }
    Ok(product)
}

fn unsigned(ty: &Ty, x: i128) -> u64 {
    let bits = int_of(ty).bits();
    (x as u64) & (u64::MAX >> (64 - bits))
}

fn trimmed(s: &str) -> &str {
    s.trim_matches([' ', '\t', '\n', '\u{b}', '\u{c}', '\r'])
}

pub fn run(f: Std, v: &mut Vec<Value>, first: &Ty, ty: &Ty) -> Result<Value, TrapCode> {
    let at = |v: &[Value], i: usize| v[i].int() as usize;
    let len = if let Some(Value::List(l)) = v.first() { l.len() } else { 0 };
    let met = match f {
        Std::VecInsert | Std::RotateLeft => at(v, 1) <= len,
        Std::VecRemove | Std::VecSwapRemove => at(v, 1) < len,
        Std::Swap => at(v, 1) < len && at(v, 2) < len,
        _ => true,
    };
    if !met {
        return Err(TrapCode::Panic);
    }
    Ok(match f {
        Std::Len => usize(match &v[0] {
            Value::Str(s) => s.len(),
            Value::Map(m) => m.len(),
            l => l.items().len(),
        }),
        Std::IsEmpty => Value::Bool(match &v[0] {
            Value::Str(s) => s.is_empty(),
            Value::Map(m) => m.is_empty(),
            l => l.items().is_empty(),
        }),
        Std::VecPush => {
            let x = v.pop().expect("an element");
            v[0].items_mut().push(x);
            Value::Unit
        }
        Std::VecPop => Value::option(v[0].items_mut().pop()),
        Std::VecInsert => {
            let x = v.pop().expect("an element");
            let i = at(v, 1);
            v[0].items_mut().insert(i, x);
            Value::Unit
        }
        Std::VecRemove => {
            let i = at(v, 1);
            v[0].items_mut().remove(i)
        }
        Std::VecSwapRemove => {
            let i = at(v, 1);
            v[0].items_mut().swap_remove(i)
        }
        Std::VecClear => {
            v[0].items_mut().clear();
            Value::Unit
        }
        Std::VecTruncate => {
            let n = v[1].int().min(1 << 40) as usize;
            v[0].items_mut().truncate(n);
            Value::Unit
        }
        Std::VecExtend => {
            let more = v[1].items().to_vec();
            v[0].items_mut().extend(more);
            Value::Unit
        }
        Std::VecDedup => {
            v[0].items_mut().dedup_by(|a, b| a.same(b));
            Value::Unit
        }
        Std::VecReserve => Value::Unit,
        Std::Swap => {
            let (i, j) = (at(v, 1), at(v, 2));
            v[0].items_mut().swap(i, j);
            Value::Unit
        }
        Std::Reverse => {
            v[0].items_mut().reverse();
            Value::Unit
        }
        Std::Sort => {
            v[0].items_mut().sort_by(Value::compare);
            Value::Unit
        }
        Std::Fill => {
            let x = v[1].clone();
            v[0].items_mut().fill(x);
            Value::Unit
        }
        Std::RotateLeft => {
            let n = at(v, 1);
            v[0].items_mut().rotate_left(n);
            Value::Unit
        }
        Std::Contains => Value::Bool(v[0].items().iter().any(|x| x.same(&v[1]))),
        Std::Find => Value::option(v[0].items().iter().position(|x| x.same(&v[1])).map(usize)),
        Std::ToVec | Std::ToText | Std::AsStr => v[0].clone(),
        Std::First => Value::option(v[0].items().first().cloned()),
        Std::Last => Value::option(v[0].items().last().cloned()),
        Std::At => {
            let i = v[1].int().min(1 << 40) as usize;
            match &v[0] {
                Value::Str(s) => Value::option(s.as_bytes().get(i).map(|b| Value::Int(*b as i128))),
                l => Value::option(l.items().get(i).cloned()),
            }
        }
        Std::PushStr => {
            v[0] = Value::text(format!("{}{}", v[0].str(), v[1].str()));
            Value::Unit
        }
        Std::PushChar => {
            let Value::Char(c) = v[1] else { panic!("the generator promised a character") };
            v[0] = Value::text(format!("{}{}", v[0].str(), char::from_u32(c).expect("a valid character")));
            Value::Unit
        }
        Std::PopChar => {
            let mut s = v[0].str().to_owned();
            let last = s.pop();
            v[0] = Value::text(s);
            Value::option(last.map(|c| Value::Char(c as u32)))
        }
        Std::TextClear => {
            v[0] = Value::text("");
            Value::Unit
        }
        Std::Upper => Value::text(v[0].str().to_ascii_uppercase()),
        Std::Repeat => Value::text(v[0].str().repeat(at(v, 1))),
        Std::StrFind => Value::option(v[0].str().find(v[1].str()).map(usize)),
        Std::StrContains => Value::Bool(v[0].str().contains(v[1].str())),
        Std::StartsWith => Value::Bool(v[0].str().starts_with(v[1].str())),
        Std::Trim => Value::text(trimmed(v[0].str())),
        Std::CharCount => usize(v[0].str().chars().count()),
        Std::ParseInt => {
            let Ty::Option(inner) = ty else { panic!("parsing gives an option") };
            let t = int_of(inner);
            Value::option(v[0].str().parse::<i128>().ok().filter(|x| t.holds(*x)).map(Value::Int))
        }
        Std::MapGet => {
            let Value::Map(m) = &v[0] else { panic!("the generator promised a map") };
            Value::option(m.iter().find(|(k, _)| k.same(&v[1])).map(|(_, x)| x.clone()))
        }
        Std::MapContains => {
            let Value::Map(m) = &v[0] else { panic!("the generator promised a map") };
            Value::Bool(m.iter().any(|(k, _)| k.same(&v[1])))
        }
        Std::MapInsert => {
            let (value, key) = (v.pop().expect("a value"), v.pop().expect("a key"));
            let m = v[0].map_mut();
            match m.iter_mut().find(|(k, _)| k.same(&key)) {
                Some(slot) => Value::some(std::mem::replace(&mut slot.1, value)),
                None => {
                    m.push((key, value));
                    Value::none()
                }
            }
        }
        Std::MapRemove => {
            let key = v[1].clone();
            let m = v[0].map_mut();
            let found = m.iter().position(|(k, _)| k.same(&key));
            Value::option(found.map(|i| m.remove(i).1))
        }
        Std::IsSome => Value::Bool(matches!(v[0], Value::Variant(1, _))),
        Std::IsNone => Value::Bool(matches!(v[0], Value::Variant(0, _))),
        Std::Unwrap => match v.swap_remove(0) {
            Value::Variant(1, mut x) => x.remove(0),
            _ => return Err(TrapCode::Panic),
        },
        Std::Or => match v.swap_remove(0) {
            Value::Variant(1, mut x) => x.remove(0),
            _ => v.swap_remove(0),
        },
        Std::Take => std::mem::replace(&mut v[0], Value::none()),
        Std::Replace => {
            let new = v.pop().expect("a new value");
            std::mem::replace(&mut v[0], new)
        }
        Std::MinOf => {
            if v[1].compare(&v[0]).is_lt() { v[1].clone() } else { v[0].clone() }
        }
        Std::MaxOf => {
            if v[1].compare(&v[0]).is_gt() { v[1].clone() } else { v[0].clone() }
        }
        Std::Abs => {
            let x = v[0].int().abs();
            if !int_of(first).holds(x) {
                return Err(TrapCode::Overflow);
            }
            Value::Int(x)
        }
        Std::CheckedAdd | Std::CheckedSub | Std::CheckedMul => {
            let op = match f {
                Std::CheckedAdd => BinOp::Add,
                Std::CheckedSub => BinOp::Sub,
                _ => BinOp::Mul,
            };
            Value::option(arithmetic(op, int_of(first), v[0].int(), v[1].int()).ok().map(Value::Int))
        }
        Std::CountOnes => Value::Int(unsigned(first, v[0].int()).count_ones() as i128),
        Std::LeadingZeros => Value::Int((unsigned(first, v[0].int()).leading_zeros() + int_of(first).bits() - 64) as i128),
        Std::TrailingZeros => Value::Int(unsigned(first, v[0].int()).trailing_zeros().min(int_of(first).bits()) as i128),
        Std::SwapBytes => {
            let t = int_of(first);
            Value::Int(t.wrap((unsigned(first, v[0].int()).swap_bytes() >> (64 - t.bits())) as i128))
        }
        Std::RotateBits => {
            let t = int_of(first);
            let (x, n) = (unsigned(first, v[0].int()) as u128, v[1].int() as u32 % t.bits());
            Value::Int(t.wrap(((x << n) | (x >> (t.bits() - n))) as i128 & ((1 << t.bits()) - 1)))
        }
        Std::Pow => Value::Int(pow(first, v[0].int(), v[1].int())?),
        Std::FloatBits => {
            let x = v[0].float();
            Value::Int(if x.is_nan() { 0 } else { x.to_bits() as i128 })
        }
        Std::Sqrt => crate::model::eval::fitted(first, v[0].float().sqrt()),
        Std::Compare => Value::Int(v[0].compare(&v[1]) as i128),
    })
}
