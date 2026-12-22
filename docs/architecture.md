# Architecture

```
source -> parse -> expand -> sema -> borrow -> prove -> lower -> opt -> codegen -> link
          AST      AST       THIR   (checks)  facts    IR       IR     machine    ELF
                    ^                                   |  \
                    +-------- interp (comptime) <-------+   +-> fast (debug) -> link
```

| Crate | Owns |
|---|---|
| `base` | interner, spans, diagnostics, index vectors, hashing, `par_for` |
| `ast`, `parse` | tokens, flat syntax arenas, lexer, parser, formatter |
| `expand` | the compile-time evaluator, `quote`, `@derive`, `name!` |
| `thir` | interned types, program tables, typed bodies: the interface between front and middle |
| `sema` | names, inference, traits, effects |
| `borrow` | moves, exclusivity, view provenance, linear values |
| `prove` | contracts, the solver, proven facts |
| `lower` | layout, monomorphization, handlers evaluated away, iterator fusion, state machines |
| `ir` | SSA IR, text form, verifier, CFG analyses |
| `interp` | reference semantics, comptime, translation validation |
| `opt` | mid-level optimizer |
| `x64` | encoder, ABI, object types |
| `fast` / `codegen` | the debug and optimizing backends |
| `link` | ELF writer, start-up stub, trap table, debug info |
| `store` | the definition store |
| `dream` | the CLI and driver |
| `std/` | the standard library, in Dream |

## Rules that keep it fast

1. **No third-party crates, no LLVM, no system linker, no libc.** Output is a static ELF written by us.
2. **Flat data.** Ids are u32, lists are ranges in pools, nodes are `Copy`. No `Box` trees, no `Rc`, no per-node allocation.
3. **One pass where one will do.** Anything super-linear needs a budget and a fallback.
4. **Functions are the unit of parallelism.** Bodies own their data; shared tables are frozen before a parallel phase.
5. **Determinism.** Output bytes never depend on thread schedule or interning order. Never iterate a hash map into output.
6. **Measure.** `bench/` holds compile-time and run-time comparisons with clang and rustc. A performance claim without a number does not go in.
7. **Diagnostics are errors in the user's terms**, with a code, a span and, where possible, the fix.

## Rules that keep it correct

- The verifier runs after lowering and after every pass in debug builds.
- Every optimizer pass is validated by differential execution in `interp`, and debug and optimized backends are compared on
  the same programs and on fuzzed IR.
- UB in IR only comes from facts the prover established or the `assume` ledger records.
