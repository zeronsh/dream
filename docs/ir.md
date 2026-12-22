# The IR

`crates/ir` defines it; the doc comments on `Inst`, `Term`, `Param`, `Mem` and the op enums are normative.
This page covers what the types cannot say. `dream-interp` is the executable reference: if the interpreter and
a backend disagree, one of them has a bug.

## Shape

- Typed SSA with block parameters instead of phis. Block 0 is the entry, has no predecessors, and its
  parameters are the function's.
- Aggregates are never SSA values. Lowering splits them into scalars or keeps them in stack slots / memory.
- Each operand `List` is owned by exactly one instruction or terminator, so it can be edited in place.
- `b1` is 0 or 1 in a register (upper bits undefined unless zero-extended) and one byte in memory.
- For narrow ints the upper register bits are undefined: consumers extend explicitly.

## Undefined behaviour vs traps

Safe source programs never reach UB. UB exists so proofs can become optimizations:
`Assume(false)`, `Unreachable`, out-of-range loads/stores, division by zero or MIN/-1, violating
`noalias`/`readonly`/`deref`/`invariant`. Anything the prover could not discharge is emitted as `Check` or `Ck`,
which trap. **Traps are effects**: they may not be reordered across a visible write, call or another trap with a
different code, but a trap may be moved *earlier* across pure code, and two identical checks may be merged.
Trapping is fatal to the process and never unwinds, so everything a trap skips is unobservable except I/O
already done. A pass may therefore hoist a loop's checks to the preheader only when the loop has no visible
effects before the trap would have fired, or by loop versioning.

An infinite loop without effects is defined behaviour: do not delete it unless it is provably finite.

## Memory and aliasing

- Different slots, a slot whose address never escapes, and different globals never alias.
- A `noalias` parameter (`mut`, `move`) is the only way to reach its memory during the call. Pointers *loaded from*
  that memory are not derived from it, and also do not alias the memory itself.
- A `readonly` parameter's pointee is not written by anyone during the call.
- `Mem::alias` classes in the same domain but with different ids are disjoint. Different domains: unknown.
  The inliner appends the callee's classes with fresh domains, and turns the callee's `noalias` parameters into one
  fresh domain with a class per parameter, so the facts survive inlining.
- There is no type-based aliasing.

## Fallible calls

A signature with `errs: Some(..)` is fallible. It is only ever called by `Invoke`, whose `ok` block receives the
results and whose `err` block receives the payload. `Fail` returns on the error path. In machine code the flag
is CF, so a check is one `jc` (docs/abi.md).

## Text form

`Module: Display` prints it, `parse::parse_module` reads it, and the two round-trip. Tests should be written in it.
See `crates/ir/src/tests.rs` for a sample using most features.
