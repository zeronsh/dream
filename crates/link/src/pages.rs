use std::collections::BTreeSet;
use std::ops::Range;

const PAGE: u64 = 4096;
const LARGEST_UNIT: u64 = 2048;
const MOST_LEFT_EMPTY: u64 = 32;
const LEAST_ALIGNMENT: u64 = 16;
const TRIED: usize = 4;
const ALIGNMENTS: [u64; 4] = [1, 16, 32, 64];

#[derive(Clone, Copy)]
pub struct Piece {
    pub size: u64,
    pub align: u64,
}

struct Unit {
    pieces: Range<usize>,
    size: u64,
    align: u64,
}

fn units(pieces: &[Piece], first_called: impl Fn(usize) -> Option<usize>) -> Vec<Unit> {
    let mut units: Vec<Unit> = Vec::with_capacity(pieces.len());
    for (i, p) in pieces.iter().enumerate() {
        units.push(Unit { pieces: i..i + 1, size: p.size, align: p.align });
        let Some(to) = first_called(i).filter(|to| *to < i) else { continue };
        let first = units.partition_point(|u| u.pieces.end <= to);
        if units[first..].iter().map(|u| u.size).sum::<u64>() > LARGEST_UNIT {
            continue;
        }
        let of = units[first].pieces.start..i + 1;
        let size = pieces[of.clone()].iter().fold(0u64, |at, p| at.next_multiple_of(p.align) + p.size);
        let align = pieces[of.clone()].iter().map(|p| p.align).max().unwrap_or(1);
        units.truncate(first);
        units.push(Unit { pieces: of, size, align });
    }
    units
}

fn filled(units: &[Unit], mut at: u64, border: u64, left: &mut BTreeSet<(u64, usize)>) -> Option<Vec<usize>> {
    let mut chosen = vec![];
    loop {
        let fits = |&&(size, i): &&(u64, usize)| at.next_multiple_of(units[i].align) + size <= border;
        let within = |align: u64| Some((border.checked_sub(at.next_multiple_of(align))?, usize::MAX));
        let found = ALIGNMENTS.iter().filter_map(|a| within(*a)).find_map(|most| left.range(..=most).rev().take(TRIED).find(fits));
        let Some(&(size, i)) = found else { break };
        left.remove(&(size, i));
        chosen.push(i);
        at = at.next_multiple_of(units[i].align) + size;
    }
    if border - at > MOST_LEFT_EMPTY {
        left.extend(chosen.iter().map(|&i| (units[i].size, i)));
        return None;
    }
    Some(chosen)
}

pub fn arranged(pieces: &[Piece], begin: u64, first_called: impl Fn(usize) -> Option<usize>) -> Vec<(usize, u64)> {
    let units = units(pieces, first_called);
    let mut left: BTreeSet<(u64, usize)> = units.iter().enumerate().map(|(i, u)| (u.size, i)).collect();
    let mut out = Vec::with_capacity(pieces.len());
    let mut at = begin;
    let mut put = |u: &Unit, at: &mut u64| {
        *at = at.next_multiple_of(u.align);
        for i in u.pieces.clone() {
            *at = at.next_multiple_of(pieces[i].align);
            out.push((i, *at));
            *at += pieces[i].size;
        }
    };
    for (i, u) in units.iter().enumerate() {
        if !left.remove(&(u.size, i)) {
            continue;
        }
        let start = at.next_multiple_of(u.align);
        let border = (start / PAGE + 1) * PAGE;
        if u.align >= LEAST_ALIGNMENT
            && u.size <= PAGE
            && start + u.size > border
            && let Some(chosen) = filled(&units, at, border, &mut left)
        {
            chosen.iter().for_each(|&i| put(&units[i], &mut at));
            at = border;
        }
        put(u, &mut at);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dice(state: &mut u64, sides: u64) -> u64 {
        *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (*state >> 33) % sides
    }

    #[test]
    fn any_functions_keep_their_alignment_and_each_has_one_place() {
        let mut d = 7;
        for case in 0..2000 {
            let count = dice(&mut d, 60) as usize;
            let largest = [40, 300, 2000, 9000][case % 4];
            let pieces: Vec<Piece> = (0..count).map(|_| Piece { size: dice(&mut d, largest), align: 1 << dice(&mut d, 7) }).collect();
            let calls: Vec<Option<usize>> = (0..count).map(|i| (dice(&mut d, 3) == 0).then(|| dice(&mut d, count as u64) as usize).filter(|to| *to != i)).collect();
            let begin = 0x400000 + dice(&mut d, 9000);
            let places = arranged(&pieces, begin, |i| calls[i]);
            let mut seen: Vec<usize> = places.iter().map(|p| p.0).collect();
            seen.sort_unstable();
            assert_eq!(seen, (0..count).collect::<Vec<_>>(), "case {case}");
            let mut end = begin;
            for &(i, at) in &places {
                assert!(at >= end && at % pieces[i].align == 0, "case {case}: function {i} at {at:#x} after {end:#x}");
                assert!(at - end < pieces[i].align.max(64) + MOST_LEFT_EMPTY, "case {case}: {} bytes are left empty before {i}", at - end);
                end = at + pieces[i].size;
            }
            for i in 0..count {
                let near = calls[i].is_some_and(|to| to + 1 == i) && pieces[i].size + pieces[i - 1].size <= LARGEST_UNIT;
                let at = |i: usize| places.iter().position(|p| p.0 == i).unwrap();
                let alone = i < 2 || calls[i - 1].is_none();
                assert!(!near || !alone || at(i) == at(i - 1) + 1, "case {case}: {i} calls the one before it");
            }
        }
    }

    #[test]
    fn a_function_that_fits_into_a_page_lies_in_one() {
        let mut d = 3;
        let pieces: Vec<Piece> = (0..3000)
            .map(|_| {
                let most = [3000, 400, 400, 400, 60, 60][dice(&mut d, 6) as usize];
                Piece { size: 8 + dice(&mut d, most), align: 32 }
            })
            .collect();
        let is_cut = |i: usize, at: u64| at / PAGE != (at + pieces[i].size - 1) / PAGE;
        let mut at = 0;
        let mut one_after_another = 0;
        for (i, p) in pieces.iter().enumerate() {
            at = u64::next_multiple_of(at, p.align);
            one_after_another += is_cut(i, at) as usize;
            at += p.size;
        }
        let places = arranged(&pieces, 0, |_| None);
        let cut = places.iter().filter(|p| is_cut(p.0, p.1)).count();
        assert!(one_after_another > 150 && cut <= 3, "{one_after_another} before, {cut} now");
        let end = places.last().map(|p| p.1 + pieces[p.0].size).unwrap();
        assert!(end <= at + at / 200, "{at} bytes before, {end} now");
    }

    #[test]
    fn functions_that_call_each_other_lie_in_one_page() {
        let small = Piece { size: 60, align: 16 };
        let mut pieces = vec![Piece { size: 1000, align: 16 }; 4];
        pieces.extend([Piece { size: 130, align: 32 }, Piece { size: 270, align: 32 }]);
        pieces.extend([small; 20]);
        let places = arranged(&pieces, 0, |i| (i == 5).then_some(4));
        let at = |i: usize| places.iter().find(|p| p.0 == i).unwrap().1;
        assert_eq!((at(4), at(5)), (4096, 4096 + 160));
    }
}
