use crate::term::{Arena, Op, T};

pub fn raw(ar: &Arena, t: T) -> String {
    let nd = ar.node(t);
    let args = || ar.args(t).iter().map(|a| raw(ar, *a)).collect::<Vec<_>>().join(", ");
    match nd.op {
        Op::Sym => {
            let h = ar.hint(t).unwrap();
            if h.as_str().is_empty() { format!("{t:?}") } else { h.to_string() }
        }
        Op::Choice => format!("choice{}.{}", ar.arg(t, 0).0, nd.payload),
        Op::BVar => format!("#{}", nd.payload),
        Op::Lin => {
            let mut s: Vec<String> = ar.args(t).iter().zip(ar.lin_coefs(t)).map(|(a, c)| if *c == 1 { raw(ar, *a) } else { format!("{c}*{}", raw(ar, *a)) }).collect();
            if ar.lin_const(t) != 0 || s.is_empty() {
                s.push(ar.lin_const(t).to_string());
            }
            format!("({})", s.join(" + "))
        }
        _ => format!("{:?}{}({})", nd.op, if nd.payload == 0 { String::new() } else { format!(":{:x}", nd.payload) }, args()),
    }
}
