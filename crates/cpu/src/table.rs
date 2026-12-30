use crate::{Arch, Cost, Cpu, Features, Kind, MAX_USES, Use};

const FLAG_SETTERS: [&str; 7] = ["cmp", "test", "add", "sub", "and", "or", "xor"];

struct Bank<'a> {
    name: &'a str,
    ports: &'a str,
    first: u32,
}

fn key(line: &str) -> &str {
    let words = if line.starts_with("bank ") { 2 } else { 1 };
    line.match_indices(' ').nth(words - 1).map_or(line, |(at, _)| &line[..at])
}

pub fn whole(name: &str, text_of: impl Copy + Fn(&str) -> String) -> String {
    let text = text_of(name);
    let Some((other, own)) = text.strip_prefix("like ").and_then(|t| t.split_once('\n')) else { return text };
    let mut lines: Vec<String> = whole(other, text_of).lines().map(str::to_owned).collect();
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

pub type Costs = Vec<[Option<Cost>; 3]>;

pub fn parse(text: &str) -> Result<(Cpu, Costs), String> {
    let (mut cpu, mut costs) = (Cpu::default(), vec![[None; 3]; Kind::ALL.len()]);
    let mut banks: Vec<Bank> = vec![];
    let mut seen = vec![false; Kind::ALL.len()];
    let mut next = 0;
    for line in text.lines() {
        let (key, rest) = line.split_once(' ').unwrap_or((line, ""));
        let wrong = || format!("cannot read `{line}`");
        let list = || rest.split(' ').map(|w| w.parse::<u32>().ok()).collect::<Option<Vec<u32>>>().ok_or_else(wrong);
        let number = || list().map(|l| l[0]);
        match key {
            "name" => {}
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
                    cpu.fuses |= 1 << FLAG_SETTERS.iter().position(|n| *n == w).ok_or_else(wrong)?;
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
                let (name, ports) = rest.split_once(' ').ok_or_else(wrong)?;
                banks.push(Bank { name, ports, first: next });
                next += ports.len() as u32;
            }
            _ => {
                let k = Kind::NAMES.iter().position(|n| *n == key).ok_or_else(wrong)?;
                let mut widths = rest.split(" / ").map(|t| cost(t, &banks).ok_or_else(wrong)).collect::<Result<Vec<_>, _>>()?;
                widths.resize(3, *widths.last().unwrap());
                costs[k].copy_from_slice(&widths);
                seen[k] = true;
            }
        }
    }
    match seen.iter().position(|s| !s) {
        Some(k) => Err(format!("no line for {}", Kind::NAMES[k])),
        None => Ok((cpu, costs)),
    }
}

fn cost(text: &str, banks: &[Bank]) -> Option<Option<Cost>> {
    if text == "none" {
        return Some(None);
    }
    let mut words = text.split(' ');
    let (latency, slots, uses) = (words.next()?.parse().ok()?, words.next()?.parse().ok()?, words.next()?);
    let mut c = Cost { latency, slots, ..Cost::default() };
    for u in uses.split('+').filter(|u| *u != "-") {
        let (times, u) = u.split_once('*').unwrap_or(("1", u));
        let (u, busy) = u.split_once('~').unwrap_or((u, "1"));
        let bank = banks.iter().filter(|b| u.starts_with(b.name)).max_by_key(|b| b.name.len())?;
        let named = &u[bank.name.len()..];
        let ports = if named.is_empty() { bank.ports } else { named };
        let ports = ports.chars().try_fold(0u32, |all, p| Some(all | 1 << (bank.first + bank.ports.find(p)? as u32)))?;
        if c.count as usize == MAX_USES {
            return None;
        }
        c.uses[c.count as usize] = Use { ports, times: times.parse().ok()?, busy: busy.parse().ok()? };
        c.count += 1;
    }
    Some(Some(c))
}
