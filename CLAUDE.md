# Dream

A programming language with its own compiler and backend. The goal is the Pareto frontier: no other toolchain
compiles faster at the same code quality, or produces faster code at the same compile time.

Read first: `docs/spec.md` (the language), `docs/architecture.md` (the pipeline and rules), `docs/ir.md`, `docs/abi.md`.

## Working here

- Several people work in parallel on `main`, each owning some crates. Commit small, then integrate often:
  `git fetch && git rebase origin/main && cargo test -q -p <your crates> && git push origin HEAD:main`. Never force-push main,
  never push something that breaks `cargo build` or another crate's tests.
- Stay inside the crates you own. The interface crates (`base`, `ast`, `thir`, `ir`, `x64/{abi,obj}.rs`) are shared: additive
  changes are fine (grep for exhaustive matches and fix them); for anything else, make the change, fix every user and say so in
  the commit message. If another crate has a bug that blocks you and the fix is small, fix it with a test.
- No third-party crates, no LLVM/Cranelift/Z3, no libc in output programs, no shelling out to assemblers or linkers.
  System tools (objdump, perf, clang, rustc) are for testing and comparison only.
- Generated programs must be correct first. Never weaken a test, skip a case or hard-code a benchmark to make it pass.
  If something is unfinished, make it a clear compile error, never silently wrong code.
- Every feature needs a test. Prefer end-to-end `.dream` programs in `tests/` once the pipeline runs, textual IR before that.
- Performance claims need numbers. The machine is shared by other builds: prefer `perf stat -e instructions:u,cycles:u` and the
  minimum of several runs over wall time from one run.
- Code style: `rustfmt`-ish with long lines allowed, comments explain why, no dead code, no speculative abstraction.
- Profiles: `cargo build` for checks, `cargo build --profile fastrel` for anything timed, `--release` for final numbers.
