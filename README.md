# Dream

A programming language with its own compiler. The goal: software as fast as the hardware allows, and as safe as that speed permits.

**This is an early preview (0.1).** The language still changes, and there will be bugs. Don't build anything on it yet that you can't afford to rewrite.

## Install

Linux (x86-64, ARM64) and macOS (Apple silicon):

```sh
curl -fsSL https://github.com/zeronsh/dream/releases/latest/download/install.sh | sh
```

Windows (x86-64), in PowerShell:

```powershell
irm https://github.com/zeronsh/dream/releases/latest/download/install.ps1 | iex
```

This puts one file, `dream`, into `~/.dream/bin` and adds that folder to your `PATH`. The first run prepares the standard library, which takes a second or two and about 450 MB of disk. To uninstall, delete `~/.dream`.

```sh
dream new hello
cd hello
dream run
```

`dream guide` shows the language in one page, `dream help` lists the commands.

## A taste

```rust
struct Empty {}

fn average(xs: [f64]) -> f64
    requires xs.len > 0
{
    xs.iter().sum() / xs.len as f64
}

fn report(line: str)
    needs Alloc, Out
    fails Empty
{
    var numbers: Vec<f64> = []
    for word in line.split(" ") {
        if word.to_f64() is Some(n) { numbers.push(n) }
    }
    if numbers.is_empty() { fail Empty {} }
    Out.println("{numbers.len} numbers, {average(numbers)} on average")
}

fn main()
    needs Alloc, Out
{
    report("3 4 8") catch { _ => Out.println("there are no numbers") }
}

test "a line without numbers is refused" {
    expect (try report("nothing here")) is Err(_)
}
```

`average` requires a list that is not empty, and the compiler proves that every caller keeps to it. Remove the `is_empty` line and the program no longer compiles:

```
error E0700: cannot prove what `average` requires
  missing: `numbers.len > 0`
  counterexample, as far as is known here: numbers.len = 0
```

What a function touches (`needs Out`) and how it can fail (`fails Empty`) are part of its signature.

## What is there

- Fast debug builds, an optimizer, a formatter, a test runner with fuzzing, a language server, packages.
- Programs for Linux, macOS, Windows and WebAssembly, and for iOS (tried in the simulator so far). No LLVM, no external linker.
- Editor support for VS Code, Cursor, Zed, Neovim and Helix in `editors/`.
- Larger programs in `examples/`, comparisons with other languages in `bench/`.

## Build it yourself

With a current Rust toolchain:

```sh
cargo build --release -p dream
```

## Licence

MIT, see `LICENSE`. Benchmarks written after other projects are listed with their licences in `bench/outside/origins.json`.
