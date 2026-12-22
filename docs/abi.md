# Calling convention (x86-64)

Source of truth: `crates/x64/src/abi.rs`. Used for every Dream function; there is no C ABI anywhere because
there is no C anywhere.

| | |
|---|---|
| Integer/pointer args | rdi rsi rdx rcx r8 r9 r10 r11, then stack |
| Float/vector args | ymm0-7, then stack |
| Results and error payloads | rax rdx rcx rsi rdi r8 r9 r10 / ymm0-7 |
| Error flag | **CF** on return from a *fallible* function: 0 = ok (`clc`), 1 = failed (`stc`). Infallible functions leave it undefined. |
| Service context | r15, pinned (`Param::CTX`) |
| Callee-saved | rbx rbp r12 r13 r14 r15 |
| Caller-saved | everything else, including all vector registers |
| Stack | rsp is 16-aligned at the `call`. Functions with 32-byte slots realign or use the known offset. No red zone (fibers and trap handling share the stack). |
| Frame pointer | none; rbp is an ordinary register |
| Upper ymm halves | may be dirty everywhere; only VEX encodings are used, so there are no transition penalties |

- **Interprocedural register allocation.** `obj::Code::clobbers` records what a function really changes. When the
  optimizing backend compiles bottom-up it uses the callee's actual set instead of the caller-saved mask. A
  function's true clobbers may never exceed `CALLER_SAVED` when its address is taken or it is exported.
- **Narrow integers** are passed with undefined upper bits.
- **Traps** are `ud2` (or an instruction listed in `Code::traps`). The process start-up code installs one SIGILL
  handler which looks the pc up in the trap table, prints the reason and source position to stderr and exits
  with status 101. Non-trapping code therefore pays nothing beyond a never-taken branch to a two-byte cold instruction.
- **Per-thread block.** `Inst::ThreadPtr` is `mov reg, fs:[0]`. Layout, in 8-byte words: 0 self pointer, 1 scratch-stack
  pointer, 2 scratch-stack limit, 3 current fiber, 4 root context, 5 stack limit, 6..16 reserved.
- **Entry.** The ELF entry stub calls `Module::entry` with rdi = initial rsp (argc, argv, envp follow it), after setting
  up the thread block and trap handler. The entry function must not return; it exits through a syscall.
- **SwitchStack** pushes rbx rbp r12-r15 onto the current stack, stores rsp to `*save`, loads rsp from `to`, pops the
  same six registers and returns with `arg` in rax. A new task's stack is prepared with six zero words, then its
  entry address; the task entry receives `arg` in rdi as well.
