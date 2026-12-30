use crate::ipo::summarize::Cost;
use crate::ipo::{inline, summarize, tail};
use crate::pm::{Body, ModCx, Pass};
use crate::summary::Summary;
use crate::{abreast, apiece, balance, bits, blocks, bytes, calls, carries, chosen, control, dce, entries, fields, guards, held, homes, keys, laws, leaps, loops, memory, moves, nests, orders, pack, pieces, promote, ranges, settle, simplify, sink, skips, stacks, standing, states, steps, stores, twins, views, words};
use dream_ir::*;

pub const ALL: &[Pass] = &[
    control::CLEAN_CFG,
    control::THREAD,
    control::THREAD_DECIDED,
    control::IF_CONVERT,
    control::IF_CONVERT_LATE,
    control::FORM_SWITCHES,
    control::MERGE_TAILS,
    control::PART_WAYS,
    simplify::SIMPLIFY,
    simplify::SIMPLIFY_LATE,
    promote::PROMOTE,
    ranges::RANGES,
    ranges::RANGES_LATE,
    memory::MEMORY,
    dce::DCE,
    inline::INLINE,
    inline::UNFOLD,
    inline::INLINE_HEADS,
    laws::LAWS,
    calls::CALLS,
    calls::HOIST_CALLS,
    tail::TAIL_RECURSION,
    tail::TAIL_CALLS,
    bits::BIT_ORDERS,
    bytes::JOIN_LOADS,
    pieces::JOIN_PIECES,
    pieces::JOIN_CONSTANTS,
    pieces::JOIN_ZEROS,
    balance::BALANCE,
    balance::RESIDUES,
    pack::PACK,
    abreast::ABREAST,
    apiece::COPY_APIECE,
    moves::JOIN_MOVES,
    nests::JOIN_NESTS,
    settle::SETTLE_STATES,
    leaps::LEAP,
    states::SPLIT_KNOWN,
    states::SPLIT_STATES,
    states::JOIN_STATES,
    steps::REUSE_STEPS,
    stores::JOIN_STORES,
    twins::JOIN_TWINS,
    blocks::SHARE_BLOCKS,
    sink::SINK,
    skips::SKIP_LOOPS,
    standing::STANDING_WORDS,
    loops::PART,
    loops::EARLY,
    loops::MAIN,
    dce::DROP_FACTS,
    guards::JOIN_GUARDS,
    orders::JOIN_ORDERS,
    entries::FREE_ENTRIES,
    stacks::ASK_FIRST,
    stacks::ASK_ONCE,
    stacks::NAME_THREAD_AGAIN,
    carries::JOIN_CARRIES,
    keys::CARRY_KEYS,
    words::WIDEN_WORDS,
    words::FORGET_EXACT,
    words::NARROW_WORDS,
    words::SHORTEN_WORDS,
    words::COUNT_IN_WORDS,
    chosen::CHOOSE_LOADED,
    fields::JOIN_FIELDS,
    views::READ_IN_PLACE,
    held::WORK_IN_PLACE,
    homes::SHARE_HOMES,
];

const FRESH: &[Pass] = &[promote::PROMOTE, words::WIDEN_WORDS, simplify::SIMPLIFY];

const TIDY: &[Pass] = &[promote::PROMOTE, words::WIDEN_WORDS, simplify::SIMPLIFY, control::CLEAN_CFG];

const SCALAR: &[Pass] = &[
    words::WIDEN_WORDS,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    control::THREAD,
    fields::JOIN_FIELDS,
];

const SETTLED: &[Pass] = &[fields::JOIN_FIELDS, memory::MEMORY, ranges::RANGES, control::THREAD, control::CLEAN_CFG];

const KNOWN: &[Pass] = &[ranges::RANGES, simplify::SIMPLIFY, control::CLEAN_CFG];

const LATE: &[Pass] = &[
    views::READ_IN_PLACE,
    fields::JOIN_FIELDS,
    control::CLEAN_CFG,
    skips::SKIP_LOOPS,
    loops::PART,
    loops::EARLY,
    control::THREAD_DECIDED,
    calls::HOIST_CALLS,
    orders::JOIN_ORDERS,
    states::JOIN_STATES,
    stores::JOIN_STORES,
    control::IF_CONVERT,
    simplify::SIMPLIFY,
    control::CLEAN_CFG,
    chosen::CHOOSE_LOADED,
    held::WORK_IN_PLACE,
    loops::MAIN,
    simplify::SIMPLIFY,
    control::THREAD_DECIDED,
    promote::PROMOTE,
    apiece::COPY_APIECE,
    memory::MEMORY,
    simplify::SIMPLIFY,
    bytes::JOIN_LOADS,
    pieces::JOIN_CONSTANTS,
    control::CLEAN_CFG,
    control::IF_CONVERT_LATE,
    control::FORM_SWITCHES,
    words::COUNT_IN_WORDS,
    ranges::RANGES_LATE,
    guards::JOIN_GUARDS,
    words::SHORTEN_WORDS,
    dce::DROP_FACTS,
    carries::JOIN_CARRIES,
];

const LAST: &[Pass] = &[
    twins::JOIN_TWINS,
    simplify::SIMPLIFY,
    balance::RESIDUES,
    simplify::SIMPLIFY_LATE,
    balance::BALANCE,
    pack::PACK,
    abreast::ABREAST,
    moves::JOIN_MOVES,
    control::MERGE_TAILS,
    control::CLEAN_CFG,
];

const END: &[Pass] = &[
    sink::SINK,
    steps::REUSE_STEPS,
    blocks::SHARE_BLOCKS,
    tail::TAIL_CALLS,
];

const INLINE_ROUNDS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Prepared {
    Not,
    Trimmed,
    Told,
}

pub(crate) fn scalar(b: &mut Body) {
    b.run_all(SCALAR);
    let forwarded = b.run(memory::MEMORY);
    b.run(views::READ_IN_PLACE);
    if b.run(ranges::RANGES) | forwarded {
        b.run(simplify::SIMPLIFY);
    }
    b.run_all(&[control::CLEAN_CFG, control::THREAD, control::CLEAN_CFG]);
}

pub fn prepare(cx: &ModCx, id: FuncId, f: Function) -> Function {
    let mut b = Body::new(cx, id, f);
    b.run_all(FRESH);
    b.f.compact();
    b.finish()
}

pub fn complete(cx: &ModCx, id: FuncId, f: Function, prepared: Prepared) -> Function {
    let was_prepared = prepared != Prepared::Not;
    let mut b = Body::after(cx, id, f, if was_prepared { FRESH } else { SETTLED });
    let calls_itself = summarize::calls_itself(&b);
    if was_prepared && calls_itself && b.run(tail::TAIL_RECURSION) {
        scalar(&mut b);
    }
    if prepared == Prepared::Told && !b.loops().loops.is_empty() {
        b.run_all(KNOWN);
    }
    if calls_itself && b.run(inline::UNFOLD) {
        b.run(promote::PROMOTE);
        scalar(&mut b);
    }
    if b.run(standing::STANDING_WORDS) {
        b.run_all(KNOWN);
    }
    if b.run(nests::JOIN_NESTS) {
        b.run_all(TIDY);
        b.run(memory::MEMORY);
    }
    if b.run(leaps::LEAP) | b.run(states::SPLIT_STATES) {
        b.run_all(TIDY);
    }
    b.run(words::FORGET_EXACT);
    b.run(words::NARROW_WORDS);
    b.run_all(LATE);
    if !b.f.sig.conv.is_own() {
        b.run(entries::FREE_ENTRIES);
    }
    if stacks::asks(&b.f) {
        b.run(stacks::ASK_FIRST);
        b.run(stacks::ASK_ONCE);
    }
    if keys::has_rounds(&b.f) {
        b.run(keys::CARRY_KEYS);
    }
    b.run_all(LAST);
    if pieces::stores_zeros(&b) {
        b.run(pieces::JOIN_ZEROS);
    }
    if b.f.sig.conv == Conv::Chain {
        b.run_all(&[control::PART_WAYS, control::CLEAN_CFG]);
    }
    b.run_all(END);
    if b.f.sig.conv == Conv::Chain && !b.cx.opts.small && stacks::asks(&b.f) {
        b.run(stacks::NAME_THREAD_AGAIN);
    }
    if b.cx.opts.cpu.arch == dream_cpu::Arch::Wasm32 {
        b.run_all(&[homes::SHARE_HOMES]);
    }
    b.f.compact();
    b.finish()
}

fn inline_calls(b: &mut Body) {
    for _ in 0..INLINE_ROUNDS {
        if !inline::has_calls(&b.f) || !b.run(inline::INLINE) {
            break;
        }
        b.run_all(FRESH);
    }
    if b.quick_ways && b.run(inline::INLINE_HEADS) {
        b.run(promote::PROMOTE);
    }
}

pub fn try_out(b: &mut Body) {
    inline_calls(b);
    scalar(b);
    b.run_all(&[loops::EARLY, simplify::SIMPLIFY, control::CLEAN_CFG, control::IF_CONVERT, simplify::SIMPLIFY, control::CLEAN_CFG, loops::EARLY]);
}

pub fn middle(cx: &ModCx, id: FuncId, f: Function) -> (Function, Summary, Cost) {
    let mut b = Body::new(cx, id, f);
    b.run(control::CLEAN_CFG);
    inline_calls(&mut b);
    scalar(&mut b);
    if laws::has_lawful_calls(&b) {
        b.run(laws::LAWS);
        inline_calls(&mut b);
        scalar(&mut b);
    }
    if calls::has_calls(&b.f) && b.run(calls::CALLS) {
        scalar(&mut b);
    }
    if summarize::calls_itself(&b) && b.run(tail::TAIL_RECURSION) {
        scalar(&mut b);
    }
    if (bits::moves_bits(&b.f) && b.run(bits::BIT_ORDERS)) | (bytes::loads_parts(&b.f) && b.run(bytes::JOIN_LOADS)) | (pieces::stores_parts(&b.f) && b.run(pieces::JOIN_PIECES)) {
        b.run_all(TIDY);
    }
    if b.run(settle::SETTLE_STATES) {
        b.run_all(TIDY);
    }
    if b.run(leaps::LEAP) | b.run(states::SPLIT_KNOWN) {
        b.run_all(TIDY);
        b.run_all(KNOWN);
    }
    b.run(views::READ_IN_PLACE);
    let (summary, cost) = summarize::finish(&mut b);
    (b.finish(), summary, cost)
}
