use crate::{Arch, Cost, Cpu, Features, FlagSetter, Kind, MAX_USES, Use};

struct Bank<'a> {
    name: &'a str,
    ports: &'a str,
    first: u32,
}

fn cut(text: &str, at: u8) -> Option<(&str, &str)> {
    let i = text.bytes().position(|b| b == at)?;
    Some((&text[..i], &text[i + 1..]))
}

fn pieces(text: &str, at: u8) -> impl Iterator<Item = &str> {
    let mut left = Some(text);
    std::iter::from_fn(move || {
        let (piece, rest) = cut(left?, at).map_or((left?, None), |(piece, rest)| (piece, Some(rest)));
        left = rest;
        Some(piece)
    })
}

fn digits<T: TryFrom<u32>>(text: &str) -> Option<T> {
    let mut all = 0u32;
    for b in text.bytes() {
        all = all.checked_mul(10)?.checked_add(char::from(b).to_digit(10)?)?;
    }
    (!text.is_empty()).then_some(all)?.try_into().ok()
}

fn key(line: &str) -> &str {
    let words = if line.starts_with("bank ") { 2 } else { 1 };
    line.match_indices(' ').nth(words - 1).map_or(line, |(at, _)| &line[..at])
}

pub fn whole(text: &str, named: impl Copy + Fn(&str) -> &'static str) -> String {
    let Some((other, own)) = text.strip_prefix("like ").and_then(|t| t.split_once('\n')) else { return text.into() };
    let mut lines: Vec<String> = whole(named(other), named).lines().map(str::to_owned).collect();
    for line in own.lines() {
        match lines.iter_mut().find(|l| key(l) == key(line)) {
            Some(l) => *l = line.into(),
            None => {
                let banks_end = lines.iter().rposition(|l| l.starts_with("bank ")).map_or(0, |at| at + 1);
                lines.insert(if line.starts_with("bank ") { banks_end } else { lines.len() }, line.into());
            }
        }
    }
    lines.join("\n")
}

pub fn parse(text: &str) -> Result<Cpu, String> {
    let mut cpu = Cpu { costs: vec![[None; 3]; Kind::ALL.len()], ..Cpu::default() };
    let mut banks: Vec<Bank> = vec![];
    let mut seen = vec![false; Kind::ALL.len()];
    let (mut next, mut after) = (0, 0);
    for line in pieces(text, b'\n').filter(|l| !l.is_empty()) {
        let (key, rest) = cut(line, b' ').unwrap_or((line, ""));
        let wrong = || format!("cannot read `{line}`");
        let list = || pieces(rest, b' ').map(digits).collect::<Option<Vec<u32>>>().ok_or_else(wrong);
        let number = || list().map(|l| l[0]);
        match key {
            "name" => cpu.name = rest.into(),
            "arch" => {
                cpu.arch = match rest {
                    "a64" => Arch::A64,
                    "wasm32" => Arch::Wasm32,
                    "rv64" => Arch::Rv64,
                    _ => return Err(wrong()),
                }
            }
            "features" => cpu.features = Features::parse(rest).ok_or_else(wrong)?,
            "fuses" => {
                for w in rest.split(' ') {
                    cpu.fuses |= 1 << FlagSetter::NAMES.iter().position(|n| *n == w).ok_or_else(wrong)?;
                }
            }
            "dispatch" => cpu.dispatch = number()?,
            "retire" => cpu.retire = number()?,
            "window" => cpu.window = number()?,
            "scheduler" => cpu.scheduler = list()?.try_into().map_err(|_| wrong())?,
            "op_cache" => cpu.op_cache = number()?,
            "fetch" => cpu.fetch = number()?,
            "decode" => cpu.decode = number()?,
            "mispredict" => cpu.mispredict = number()?,
            "load_gpr" => cpu.load_gpr = number()?,
            "load_vector" => cpu.load_vector = list()?.try_into().map_err(|_| wrong())?,
            "store_forward" => cpu.store_forward = list()?.try_into().map_err(|_| wrong())?,
            "cache" => [cpu.l1_kib, cpu.l2_kib] = list()?.try_into().map_err(|_| wrong())?,
            "vector_bytes" => cpu.vector = number()?,
            "rmw_slots" => cpu.rmw_slots = number()?,
            "align_loop" => cpu.align_loop = number()?,
            "loop_ops" => cpu.loop_ops = number()?,
            "unlaminates_indexed" => cpu.unlaminates_indexed = true,
            "spreads_forwards" => cpu.spreads_forwards = true,
            "reads_result" => {
                for name in rest.split(' ') {
                    let all = &mut cpu.reads_result;
                    *match name {
                        "popcnt" => &mut all.popcnt,
                        "lzcnt" => &mut all.lzcnt,
                        "tzcnt" => &mut all.tzcnt,
                        "lowest_bit" => &mut all.lowest_bit,
                        "ones" => &mut all.ones,
                        _ => return Err(wrong()),
                    } = true;
                }
            }
            "bank" => {
                let (name, ports) = cut(rest, b' ').ok_or_else(wrong)?;
                banks.push(Bank { name, ports, first: next });
                next += ports.len() as u32;
            }
            _ => {
                let is_next = Kind::NAMES.get(after).is_some_and(|n| *n == key);
                let k = if is_next { after } else { Kind::NAMES.iter().position(|n| *n == key).ok_or_else(wrong)? };
                let mut widths = pieces(rest, b'/').map(|t| cost(t.trim_ascii(), &banks));
                let first = widths.next().flatten().ok_or_else(wrong)?;
                let mut last = first;
                for each in &mut cpu.costs[k][1..] {
                    last = widths.next().map_or(Ok(last), |w| w.ok_or_else(wrong))?;
                    *each = last;
                }
                if widths.next().is_some() {
                    return Err(wrong());
                }
                cpu.costs[k][0] = first;
                (seen[k], after) = (true, k + 1);
            }
        }
    }
    match seen.iter().position(|s| !s) {
        Some(k) => Err(format!("no line for {}", Kind::NAMES[k])),
        None => Ok(cpu),
    }
}

fn cost(text: &str, banks: &[Bank]) -> Option<Option<Cost>> {
    if text == "none" {
        return Some(None);
    }
    let (latency, rest) = cut(text, b' ')?;
    let (slots, uses) = cut(rest, b' ')?;
    let mut c = Cost { latency: digits(latency)?, slots: digits(slots)?, ..Cost::default() };
    for u in pieces(uses, b'+').filter(|u| *u != "-") {
        let (times, u) = cut(u, b'*').unwrap_or(("1", u));
        let (u, busy) = cut(u, b'~').unwrap_or((u, "1"));
        let bank = banks.iter().filter(|b| u.starts_with(b.name)).max_by_key(|b| b.name.len())?;
        let named = &u[bank.name.len()..];
        let ports = if named.is_empty() { bank.ports } else { named };
        let ports = ports.bytes().try_fold(0u32, |all, p| Some(all | 1 << (bank.first as usize + bank.ports.bytes().position(|b| b == p)?)))?;
        if c.count as usize == MAX_USES {
            return None;
        }
        c.uses[c.count as usize] = Use { ports, times: digits(times)?, busy: digits(busy)? };
        c.count += 1;
    }
    Some(Some(c))
}
