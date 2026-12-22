use dream_x64::obj::Code;

const UNVISITED: u32 = u32::MAX;

pub fn stack_needs(code: &[Option<Code>]) -> Vec<Option<u32>> {
    let n = code.len();
    let mut needs: Vec<Option<u32>> = vec![None; n];
    let mut order = vec![UNVISITED; n];
    let mut low = vec![0u32; n];
    let mut finished = vec![false; n];
    let mut component = vec![];
    let mut work: Vec<(usize, usize)> = vec![];
    let mut next = 0;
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
            let callees = code[f].as_ref().map_or(&[][..], |c| &c.callees);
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
                needs[f] = code[f].as_ref().filter(|c| !c.has_indirect_calls).and_then(|c| {
                    let deepest = callees.iter().try_fold(0, |m, g| needs[g.0 as usize].map(|k| m.max(k)))?;
                    c.frame_size.checked_add(deepest)
                });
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
