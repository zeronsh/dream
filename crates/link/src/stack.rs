use crate::Program;
use dream_ir::FuncId;
use dream_obj::EXTERN_PREFIX;

const UNVISITED: u32 = u32::MAX;
const NEED_OF_C_FUNCTIONS: u32 = 16 << 10;
const NEED_OF_SYSTEM_FUNCTIONS: u32 = 1 << 10;
const KEEPS_UNTIL_OVER: &str = "std.until.keep_until_over";
const GIVES_BACK_KEPT: &str = "std.until.give_back_kept";

pub fn stack_needs(p: &Program<'_>) -> Vec<Option<u32>> {
    let code = p.code;
    let n = code.len();
    let mut needs: Vec<Option<u32>> = vec![None; n];
    let mut order = vec![UNVISITED; n];
    let mut low = vec![0u32; n];
    let mut finished = vec![false; n];
    let mut component = vec![];
    let mut work: Vec<(usize, usize)> = vec![];
    let mut next = 0;
    let giver = p.module.decls.iter().position(|d| d.name == GIVES_BACK_KEPT);
    let of_giver: Vec<FuncId> = giver.map_or(vec![], |g| {
        let kept = p.module.decls.iter_enumerated().filter(|(_, d)| d.name.starts_with(KEEPS_UNTIL_OVER) && d.name.contains(".callback")).map(|(f, _)| p.module.home(f));
        code[g].iter().flat_map(|c| &c.callees).copied().chain(kept).collect()
    });
    for root in 0..n {
        if order[root] != UNVISITED {
            continue;
        }
        work.push((root, 0));
        while let Some(&mut (f, ref mut edge)) = work.last_mut() {
            if *edge == 0 {
                order[f] = next;
                low[f] = next;
                next += 1;
                component.push(f);
            }
            let callees = if giver == Some(f) { &of_giver[..] } else { code[f].as_ref().map_or(&[][..], |c| &c.callees) };
            if let Some(callee) = callees.get(*edge) {
                *edge += 1;
                let callee = callee.0 as usize;
                if order[callee] == UNVISITED {
                    work.push((callee, 0));
                } else if !finished[callee] {
                    low[f] = low[f].min(order[callee]);
                }
                continue;
            }
            work.pop();
            if let Some(&(caller, _)) = work.last() {
                low[caller] = low[caller].min(low[f]);
            }
            if low[f] != order[f] {
                continue;
            }
            let recursive = component.last() != Some(&f) || callees.iter().any(|c| c.0 as usize == f);
            if !recursive {
                let is_extern = || p.module.decls.raw[f].name.starts_with(EXTERN_PREFIX);
                needs[f] = code[f].as_ref().filter(|c| !c.has_indirect_calls || giver == Some(f)).and_then(|c| {
                    let deepest = callees.iter().try_fold(if c.asks_system { NEED_OF_SYSTEM_FUNCTIONS } else { 0 }, |m, g| needs[g.0 as usize].map(|k| m.max(k)))?;
                    c.frame_size.checked_add(deepest)
                });
                if code[f].is_none() && is_extern() {
                    let runs_on_own_stack = p.module.decls.raw[f].name.contains('@');
                    needs[f] = Some(if runs_on_own_stack { 0 } else { NEED_OF_C_FUNCTIONS });
                }
            }
            while let Some(g) = component.pop() {
                finished[g] = true;
                if g == f {
                    break;
                }
            }
        }
    }
    needs
}
