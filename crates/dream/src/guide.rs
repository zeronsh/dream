use crate::{EXIT_FAILURE, diagnostics};
use dream_base::{Symbol, similar::Closest};
use std::process::ExitCode;

pub struct Topic {
    pub name: &'static str,
    pub title: &'static str,
    pub text: &'static str,
    pub program: &'static str,
    pub notes: &'static [(&'static str, &'static str)],
    pub session: &'static str,
}

macro_rules! topic {
    ($name:literal, $title:literal, $text:literal, $notes:expr) => {
        Topic { name: $name, title: $title, text: $text, program: include_str!(concat!("../../../tests/guide/", $name, ".dream")), notes: &$notes, session: "" }
    };
}

const START: &str = "\
Dream: a compiled language with explicit effects, no garbage collector and no references to annotate.
Put a program in main.dream. Then:
  dream run main.dream ARGS     build and run (`dream check` only looks for errors, `-O` optimizes)
  dream fix main.dream          apply every fix the compiler is sure of; run it first when there are errors
  dream test main.dream         run the `test` blocks; `dream test main.dream WORD` only those with the word in the name
  dream run main.dream --trace NAME   print arguments, changes and results of a function; more: `dream guide debugging`
  dream api NAME..              exact signatures of a type, service or module: `dream api Vec Map str In Fs`
  dream api --search WORDS      find a function: `dream api --search read line`
  dream guide TOPIC             more about one topic, listed at the end
Do not guess names of std: ask `dream api`, one call with several names.

";

const RULES: &str = "\
RULES
- A newline ends a statement. Blocks are expressions and give their last value. `let` never changes, `var` does. No semicolons,
  no parentheses around conditions. Comments are `// ..`. A field is read and a method called with `.`, also on types: `Vec.new()`.
- Clauses follow the signature: `needs` lists the services a function uses (directly or through callees), `fails` its errors.
  `dream fix` adds missing ones. Common services: Alloc (growing a Vec, String or Map), Out, Err, In, Fs, Env, Proc, Clock, Rand,
  Net, Io (tasks). `main` may need all of these; std provides them. Services are always in scope and are called by name: `Out.println(..)`.
- `fail E` leaves with an error. A call that can fail is handled where it stands: `f()?` passes the error on,
  `f() else { value or return }` ignores it, `f() catch { Pattern => .., e => .. }` looks at it. `Option` takes `?` and `else` too.
  There is no exception and no need for `Result` in signatures; `try f()` makes one.
- Parameters are borrowed for reading. `mut` parameters may be changed, `move` parameters are taken; the caller repeats the word:
  `change(mut xs)`, `take(move xs)`. The receiver of a method is written without it: `xs.push(1)`.
- `str` is a view of text, `String` owns it; `[T]` is a view of a list, `Vec<T>` owns it. Owned ones are accepted where a view is
  expected. A view cannot outlive what it points into: return `.to_string()` or `.clone()` of it instead. Numbers, `bool`, `char`, `str` and
  structs of only such are copied; everything else moves with `move x`.
- `\"{expr}\"` formats: `{x:?}` debug, `{x:.2}`, `{x:>8}`, `{x:08x}`; `\\{` is a brace. It is a `str` where it is used at once; ask for the
  owned one with a type: `let s: String = \"{x}\"`.
- Integers: a literal is `i64` unless the context says otherwise; nothing converts by itself: `x as u32`. Lengths and indices are `usize`.
- `f16` takes 2 bytes, for buffers and colors: each step is the exact result rounded to `f16`. The processor calculates it as `f32`, so it saves room, not time; on a card `/`, `sqrt` and `mul_add` may differ in the last digit.
  Overflow, a bad index and division by zero stop the program with a panic. `+% -% *%` wrap, `+| -|` saturate (there is no `*|`); `checked_add` and `checked_mul` give an Option.
- `requires`, `ensures` and `invariant` are proven when compiling; use them only when you want a proof. `assert` is a proof too: for a run-time
  test write `if !ok { panic(\"..\") }`, and `expect` inside a `test`.

";

pub struct Habit {
    pub wrong: &'static str,
    pub right: &'static str,
}
const fn habit(wrong: &'static str, right: &'static str) -> Habit {
    Habit { wrong, right }
}

pub const ITEMS: &[Habit] = &[
    habit("fn main() -> Result<(), E>", "fn main(args: [str]) needs Out fails IoError { Out.println(\"{args.len}\") }"),
    habit("fn f(x: &str) -> Result<u32, Bad>", "fn f(x: str) -> u32 fails Bad { x.to_u32() else { fail Bad } }"),
    habit("needs Out + In   fails A | B", "fn g() needs Out, In fails Bad, IoError { fail Bad }"),
    habit("#[derive(Clone, Debug)] struct P {}", "@derive(Eq, Clone, Debug) struct P { x: i64 = 0, tags: Vec<str> = [] }"),
];

pub const STATEMENTS: &[Habit] = &[
    habit("let mut n = 1", "var n = 1"),
    habit("let first = &mut xs[0]; *first += 1", "let first = mut xs[0]; first += 1"),
    habit("println!(\"{} {:.1}\", x, f)", "Out.println(\"{x} {f:.1}\")"),
    habit("let s = format!(\"{x}\")", "let s: String = \"{x}\""),
    habit("let n: i64 = text.parse()?", "let n = text.to_i64() else { return }"),
    habit("std::env::args()  (args[0] is the program)", "let first = args.at(1) else { \"none\" }"),
    habit("io::stdin().read_to_string(..)", "let input = In.read_all()?"),
    habit("std::process::exit(1)", "Proc.exit(1)"),
    habit("return Err(Bad)", "fail Bad"),
    habit("match read(text) { Ok(v) => v, Err(e) => 0 }", "let v = read(text) catch { Bad => 0 }"),
    habit("if let Some(v) = o { }", "if o is Some(v) && v > 0 { Out.println(\"{v}\") }"),
    habit("while let Some(v) = xs.pop() { }", "while xs.pop() is Some(v) { Out.println(\"{v}\") }"),
    habit("let c = x > 0 ? 1 : 2", "let c = if x > 0 { 1 } else { 2 }"),
    habit("for v in xs.iter_mut() { *v += 1 }", "for mut v in mut xs { v += 1 }"),
    habit("for i in range(3) { }", "for i in 0..3 { Out.println(\"{i}\") }"),
    habit("xs.iter().map(|v| v * 2).collect::<Vec<_>>()", "let ys: Vec<i64> = xs.iter().map(|v| v * 2).collect()"),
    habit("let zeros = vec![0; n]", "let zeros: Vec<u8> = [0; xs.len]"),
    habit("xs.sort_by_key(|v| Reverse(v))", "xs.sort_by(|a, b| b.cmp(a))"),
    habit("HashMap::new()", "var ages: Map<String, i64> = Map.new()"),
    habit("let v = m[\"a\"]", "let v = m.get(\"a\") else { 0 }"),
    habit("*m.entry(k).or_insert(0) += 1", "m.update(\"a\".to_string(), 0) |mut n| { n += 1 }"),
    habit("s = s + text", "s.push_str(text)"),
    habit("text[0] == 'a'", "if text.len > 0 && text[0] == b'a' { return }"),
    habit("panic!(\"no {x}\")", "panic(\"no {x}\")"),
];

pub const TOPICS: &[Topic] = &[
    topic!("types", "structs, enums, traits, generics, numbers", "\
Variants are written without the name of their enum wherever the type is known. A `match` covers every case; its arms are separated by
newlines or commas, and `_` stands for the rest. `match mut s` changes what is inside in place, or all of `s`. `T?` is `Option<T>`. A trait may have default bodies, and constants: `const SIDES: u32`, read as `T.SIDES`. `@derive(Eq, Ord, Hash, Clone, Debug, Default,
Display, Json)` writes the usual ones; a struct whose parts are all copyable is copied without asking, unless it has an `impl Clone` of its own. `/` truncates toward zero.
`any Area` is a value of any type that has the trait, owned like every other: in lists, fields and results, `view any Area` lends one. A generic
function is compiled for each type, `any` is one type whose methods are looked up when the program runs. `B: Bag<Item = u8>` also says what an
associated type is.
A type parameter may stand for a view. Where a value is kept beyond what it was made from (read out of a text, received from a task), ask for
`T: Owned`: it holds for every type that borrows nothing, and the compiler says so when it is missing or not needed.", [
        ("Rect { w, h } if w == h", "a guard"),
        ("Circle(r) => r *= 2.0", "`r` is a name for the number in `s`"),
        ("is Rect { mut h, .. }", "one part of one case, to be changed"),
        ("Vec<any Area> =", "values of different types in one list"),
    ]),
    Topic {
        name: "modules",
        title: "a program of several files, `pub`, comments above items",
        text: "\
Every file is a module. `use shop.prices` reads `shop/prices.dream`, seen from the folder of the file that is built, and `prices.total(..)` calls into it; `use shop.prices.{Price, total}` takes single
names. Only what has `pub` can be used from other files; the fields of a `pub struct` are seen with it. Files may use each other in a circle. The comment right above an item, `//` or `///`, is what an
editor shows with its name. `dream run main.dream`, `check` and `test` take all files that `main.dream` uses; `dream api shop/prices.dream Price` shows the signatures. Code for several programs: `dream guide packages`.",
        program: concat!(include_str!("../../../tests/guide/modules.dream"), "\n// shop/prices.dream\n", include_str!("../../../tests/guide/shop/prices.dream")),
        notes: &[("fn rounded", "without `pub`: only for this file"), ("prices.total", "through the name of the module")],
        session: "",
    },
    topic!("effects", "services, handlers, errors", "\
A service is a set of functions whose meaning the caller decides. `provide S = handler` sets it for the rest of the block, also for everything
called from there: that is how tests replace the file system, the clock or the output. Handlers are structs that implement the service; a field
`mut T` borrows a variable for that time. An error is any struct or enum. `impl From<A> for B` lets `?` turn an A into a B.
Std has handlers for tests: std.io.{CollectOut, CollectErr}, std.os.{MemFs, TextIn, FakeEnv, FakeClock}, std.rand.Random.", [
        ("provide Log = ToErr {}", "for the rest of `main`"),
        ("Io(NotFound) => 2", "patterns nest"),
        ("into: mut Vec<String>", "borrowed while it is provided"),
    ]),
    topic!("ownership", "borrowing, moving, views, linear values, defer", "\
`let x = place` borrows when the type is not copyable; `let x = move place` takes. While a view of something is still used later, the thing cannot be
changed, moved or freed: E0503 and E0505 tell which view. The usual ways out: use the view before the change, copy it (`.to_string()`, `.clone()`), or keep
an index instead of a view. `let x = mut place` names a place: until the last use of `x`, the place is changed and read through it only.
A function may return a view of its arguments, never of its locals. A struct may hold views (`text: str`); then it cannot
outlive them. A field `title: str from ()` holds only texts and lists that are written in the program, so the struct is still `Owned`; a parameter `title: str from ()` takes only those, so it can fill such a field. `from` says where views come from: `mut out: Vec<str> from line` lets a function keep views of `line` in `out`, and a result `str from text`
is a view of `text` only, so the other arguments are free again. `from (a, b)` lists several, `from self` works too, also in `fn(..)` types and closures. Behind the errors it says the same of them:
`fails Bad from text`, or `from ()` when it holds nothing but texts that are written in the program. The list is complete: a result that may also hold text made here says `from (text, Alloc)`. In one call an argument that is `mut` or `move` may not overlap another argument: read what is needed into a `let` first.
A `linear` value must be used up exactly once on every path. `defer` runs its expression when the block ends, however it ends.", [
        ("let size = longest(b.lines).len", "a number, not a view: `b` is free again"),
        ("cut(text, \",\", mut parts)", "`parts` holds views of `text` now, not of the comma"),
        ("let lines = finish(move b)", "`b` is gone from here on"),
        ("for mut n in mut numbers", "changes the elements in place"),
        ("let last = mut b.lines[b.lines.len - 1]", "a name for the place, not a copy"),
    ]),
    topic!("contracts", "requires, ensures, invariant, law", "\
Contracts are proven for all inputs when compiling, never tested at run time; what cannot be proven is an error (E0700 at a call, E0701 for a result).
`result` is the result, `old(x)` the value at entry, `implies` the arrow. `forall` and `exists` go over ranges, the elements of a list and the cases of
an enum: `forall i, j in 0..n: P`, `forall x in xs: P`, `forall s in Side: P`; `sorted(xs)` and `permutation(a, b)` speak about lists,
`identical(a, b)` says that two values are the same in every part, also where their type has no `==`.
Loops need an `invariant`: what holds before every round; `decreases` shows that they end. `assert P` adds a step,
`assert P by lemma(x)` one that a `law` or the `ensures` of a `ghost fn` proves; under `forall x in xs: P` the lemma may speak about `x`.
A `ghost fn` that calls itself in such a step, with a smaller number, list or part of a value, is a proof by induction.
An `invariant` in a struct holds wherever others see a value; the body of a function may break it for a while. Only contracts and ghost code read `ghost`
fields and variables, and nothing of them is left in the program: `ghost let before = xs`, `ghost self.count += 1`.
A ghost number is a whole number without bounds, also as `usize`: a lemma about a `usize` says nothing for `t.k` until an invariant says `0 <= k && k < N`.
`@sampled` before a law: `dream test` tries it on random values and shows the smallest that fail; it proves nothing, and nothing can rest on it.
`@folded` before a ghost fn: only the proofs of its own file see what it says, for others it is a name that contracts hand on. Proofs about
large values stay fast that way; a `ghost fn` of that file states what others need to know.
If a `requires` cannot be proven at a call, test it with `if` before the call.
The `law`s and `ghost fn`s of shapes.dream may stand in shapes.proof.dream next to it: they see everything of that module, and it sees them.
When proofs took about a second to find, the build of a program with a `dream.toml` or `dream.assume` writes `dream.proofs` next to it: how each of them was found; for a package a small part of that is enough, all programs that use it save it. Commit that file:
the first build after a clone, on any machine, then checks these proofs instead of looking for them. Nothing in it is believed, a line that no longer fits is looked for again, and `--locked` never writes it.", [
        ("invariant forall j", "true at the start of every round"),
        ("if n <= 1000", "proves the `requires` of sum_to"),
        ("invariant count", "about every Tally that others see"),
        ("by growth", "induction: the lemma calls itself for the shorter list"),
        ("@sampled", "tried by `dream test`, not proven; the types need `@derive(Sample)`"),
        ("ghost self.steps", "ghost state changes only where `ghost` stands before it"),
    ]),
    topic!("collections", "Vec, Map, Set, MinHeap, iterators, generators", "\
`[a, b]` is an array, or a Vec where one is expected. `Map` and `Set` have no order to rely on; std.btree has sorted ones, `std.index.Index` finds entries that a list of your own keeps. Methods of `[T]` also work on Vec,
those of `str` also on String. Iterators are lazy; `collect()` makes a Vec. The elements of `for x in xs` are borrowed. A function that returns `Iter<T>`
and contains `yield` is a generator.", [
        ("ages.update(", "insert the start value if missing, then change it"),
        ("xs.pop() else", "an Option with a default"),
    ]),
    topic!("text", "str, String, char, bytes, formatting", "\
Text is UTF-8; `len`, indices and slices count bytes, and `text[i]` is a `u8`: compare it with `b'x'`. `chars()` gives `char`s: compare them with `'x'`.
A `str` is always whole characters: `text[a..b]` stops the program when an end is inside of one, `text.is_boundary(i)` asks. Ends from `find`, `len`
and `char_indices` are right; for parts of something else cut `text.bytes()`, and `str.from_utf8(bytes)` gives an `Option`. `to_upper` and `to_lower` change the letters A to Z only.
Conversions give an `Option`: to_i64 to_u32 to_usize to_f64. `words()` splits at white space, `lines()` at line ends, `split(p)` at a char or a str.
Formats: `{x:>8}` right, `{x:<8}` left, `{x:^8}` middle, `{x:08}` zeros, `{x:x}` hex, `{x:b}` binary, `{x:.2}` decimals, `{x:?}` debug.", [
        ("r\"raw", "nothing is replaced in a raw string"),
        ("r#\"", "one with quotes inside; `r##\"..\"##` when `\"#` occurs too"),
        ("let owned: String", "the type asks for an owned copy"),
    ]),
    topic!("files", "files, folders, arguments, environment, processes", "\
`args[0]` is the program. Relative paths start at the current folder. `Fs.read_text` and `Fs.write_text` handle a whole file at once; `Fs.open` gives a linear `File`
that must be closed on every path, which `defer` does. What `Out` prints into a pipe or a file is held back until it is much or the program ends: `Out.flush()` before a long wait shows it at once. A failing `main` prints `error: ..` and exits with status 1; `Proc.exit(n)` ends at once.", [
        ("defer Fs.close(move file)", "runs on every way out"),
        ("e => fail e", "all other errors go on"),
    ]),
    topic!("concurrency", "tasks, channels, threads", "\
Tasks of `Io` run on one thread and switch only where they wait. `Io.both` runs two things, `Io.scope` any number and ends when all have ended; the first failure cancels
the others, which then fail with `Cancelled` where they wait. `Io.race(|| .., || ..)` and `Io.race_each(items, |x| ..)` give what ends first, value or error; the others are cancelled and
over by then. `Io.within(limit, || ..)` gives `None` when the time is up. `par_map`, `par_each` and `par_change` of lists use all cores; their closures may not change captured variables.
The `Net` and `Io` of `main` serve one thread. A closure of `par_map` that needs them provides its own: `provide Io = TaskIo.new()` and `provide Net = OsNet {}` (std.task, std.net).
Tasks that change one value share it in a `Lock`. A server accepts a connection within the task that serves it: `tasks.spawn || { let socket = Net.accept(listener)?; .. }`.
A function whose parallel closures need memory says `needs shared Alloc`. Its callers say the same, up to `main` or to a `provide Alloc = SharedArena.new()`; `SharedHeap {}` gives back what is dropped, as a server needs it.", [
        ("Io.within(millis(5))", "None: the time was up"),
    ]),
    topic!("durable", "files that survive a power failure, journals, tests in a made up world", "\
A write reaches the disk with `Fs.sync(file)`; a new, renamed or removed name with `Fs.sync_folder(folder)`. `Fs.replace(path, bytes)` changes a small file whole or not at
all and needs no sync after it; `Fs.write_synced(file, parts)` appends and syncs, with a position only what it wrote itself. Inside of tasks these pause only the task. `Journal` of the package `actor` (`dream add actor`) puts the records of all tasks that wait
into one write and one sync. After a sync that failed nothing written since the last one can be trusted, also if the next sync succeeds: start again from what the disk has.
A program that was only stopped leaves data that is not synced yet: sync what was read before relying on it.
`sim.each_seed` runs a test many times; the seed decides which task runs next, time, delays and what the disk keeps. After a power failure each sector of 512 bytes holds any
version written since the last sync, sizes and names likewise; `Guarantees.{EXT4, XFS, APFS}` keep more, the default is what POSIX promises. `world.net()` loses, repeats and
delays, `net.cut(a, b)` parts two hosts, `world.machine(net, ip)` is a disk and a host that lose power together. `dream test --seeds 100000 FILE` tries more seeds, `--seed` runs the one that
failed again. Everything in such a test must come from the world: `world.tasks()`, `world.disk()`, `world.random()`, `world.clock()`.", [
        ("if line.len < 9", "torn: a sector of the line was not written"),
        ("Fs.cut(file", "what was not whole goes away before anything is added"),
        ("journal.append(record(n)", "returns when it is on the disk"),
    ]),
    topic!("actors", "state that survives: many actors with a name, their events on the disk", "\
Actors are the package `actor`, which comes with the compiler: `dream add actor`. An actor is a state with a name that changes only by events. `@actor` above an `impl` makes every `pub fn` a message: `bank.of(name).pay(5)?` wakes the actor, waits for its
turn, runs the method and returns when its events are on the disk; `Account.host(folder, |bank| ..)` runs them all. `apply` is the one place where the state changes; a method
calls `self.apply(event)` and looks at the state through `self`. State and events are `@derive(Pack)`. One message at a time for each actor, all others go on meanwhile, and all
of them share one sync. A method that fails leaves nothing behind. After `Full`, `Closed` or `Deadlock` (actors ask
each other in a circle) nothing happened; after `Disk` or `Cancelled` ask again how things stand. `one.unless_full()` fails with `Full` instead of waiting behind `most_waiting` others; `one.act(|mut turn| ..)` does several
things in one turn. Actors sleep after `idle` without a message, only their number and their place on the disk stay in memory. `fn alarm(self) -> Option<Time>` says when `ring`
runs, also after a restart; `ring` has to change that time. When an event or the state gets another type, keep the old one and write `@from(1) fn name(old: Old) -> New`; a
missing step is an error of `host`, and nothing is lost. When the power fails before the answer, the change may
have happened: give a message a number of its own if it must not happen twice.", [
        ("fn apply(mut self", "the only place where the state changes, also when an actor wakes"),
        ("fails No", "a method that fails leaves nothing behind"),
        ("@from(1)", "events of version 1 are still on some disk"),
        ("bank.of(from).take", "two actors, two turns: a power failure may come in between"),
        ("Io.sleep(hours(2))", "the alarm rang meanwhile, though the program had stopped in between"),
    ]),
    topic!("testing", "tests that look for inputs, orders and worlds that fail", "\
A test may have parameters: `test \"name\"(xs: [u8], n: u32) requires n > 0 { .. }`. `dream test` tries made up values; `dream test --fuzz FILE` tries millions, guided by the code they
reach and by what is compared, for 10 seconds each (`--fuzz=60`). What fails is made small and shown as a line `@case(..)`: put it above the test and it is tried every time. Types of your own need
`@derive(Sample)`. What was found stays in `.dream/fuzz`, `--replay=FILE` runs one of them. Write down what must hold for all inputs: that a way back gives the same, that a simple version agrees, that nothing panics.
`every_order` runs a test in every order that threads, tasks of `TaskIo` and the memory of ARM allow, and says how many there are; `dream test --orders FILE` goes through them all, plain `dream test`
runs it once, in the order that comes. Keep such a test small: two or three threads, a few steps.
In `sim.each_seed` (`dream guide durable`) `--fuzz` looks for rare states of a whole system; `sim.saw(who, doing, [numbers])` says which state a node is in, so that new ones are looked for.
`dream test --coverage FILE` shows lines and branches that no test reaches, and which conditions are proven, tested or only assumed. All of these have `--diagnostics=json`.", [
        ("@case([7, 7, 7, 9])", "tried every time, before the made up values"),
        ("expect decode(runs) == bytes", "a way there and back"),
        ("requires steps.len < 50", "others are not tried"),
        ("sign.publish(1)", "with `put` instead, `--orders` shows the order in which it fails"),
    ]),
    Topic {
        name: "debugging",
        title: "panics, traces, tests, undefined behaviour, shrinking a program",
        text: "\
There is no debugger to attach; the commands print what one would show. Without `-O`, `dream run` and `dream test` answer a panic with the values
involved, the calls that led there and their variables. `--trace FUNCTION` or `--trace FILE:LINE`, right after the file, prints arguments, changes and
results; several are separated by commas, and `--limit N` ends the trace (default 200 lines). `dream test FILE NAME..` runs the tests with one of these
words in the name; only failures are printed. `--interp` runs step by step and stops at the first undefined behaviour, which only a false `assume` or a bug
of the compiler can cause. `dream reduce FILE --says TEXT -- COMMAND` shrinks a program while the command still fails and prints TEXT. `dream query
NAME` or `dream query FILE:LINE:COLUMN` shows the definition, uses and callers, and through which calls a function needs a service or fails.",
        program: include_str!("../../../tests/debug/session.dream"),
        notes: &[],
        session: include_str!("../../../tests/debug/session.expect"),
    },
    topic!("speed", "references into a region, vectors, bytes, dispatch, what to look at first", "\
Build with `-O`; `--cpu=native` uses all that this machine has. Bounds and overflow checks that can be proven away are gone, so say what is known: `let xs = xs[0..n]` before a loop,
`requires`, or `for x in xs` instead of an index. `provide Alloc = Arena.new(size)` makes allocation a few instructions and frees everything at once.
The system gives memory in pages of up to 2 MB, and the first use of each takes 0.1 to 1 ms. `Alloc.prepare(size)` has that many bytes in memory now, for instance while a game loads: what is made next lies there, a `Heap` keeps it and does its own work in shorter steps. It needs room for what a `Heap` holds in advance too, up to twice what is in use.
It is meant for games and sound, where a wait of 0.1 ms in the middle of a frame is too long; other programs are not faster with it.
A thread that rests for a second in `Clock.pause`, a read, a lock or a wait for a task, thread or child gives the system back what its heaps hold and do not use, with `-O`. One that is about to rest outside of `std`, in the event loop of a window for instance, says so with `give_back_idle()` of `std.alloc`: it may be called each time and takes at most a tenth of the time. Without that call a thread that sleeps there keeps its idle memory, also while others work. Under `Cores` that holds for the frame that provided its heap before `Cores` began and for a task that sleeps longer than a second; a task with a heap of its own that waits for something else makes the call before.
`a.mul_add(b, c)` is `a * b + c` rounded once instead of twice, often faster too; Dream never makes one of the other by itself, the results would differ.
`std.refs.Ref<T>` is a pointer to a cell in the current region: no check, no count, cycles allowed; `Cells` are many neighbouring ones, `Slots` with `Key` frees one by one.
`std.room.Room<T, N>` has room for N values without writing them first and without `Alloc`. `Simd<T, N>` gives the same lanes on every machine. A `match` on an opcode in a
`loop` jumps from each arm straight to the next. `@ordered` keeps the order of fields, `@align(64)` raises the alignment, above a function that of its code, `@lends(inside)` above a wrapper lets fields and methods of what `inside(self)` gives be used on it directly, read-only, and `==`, `<`, `!`, `x[i]` and conditions read it where the wrapper has no `Eq`, `Ord` or `Index` of its own, while a pattern means the wrapper, `std.mem.Plain` data is viewed as bytes and back;
`bytes.read<u32>(at)` checks once. `std.cpu.{likely, unlikely}`, `xs.prefetch(i)`, `Atomic` with `publish`, `observe`, `peek` and `put` for weaker orders than `load` and `store`,
`std.cpu.pause()` in a loop that waits for another thread.
Modules that begin with `@trusted` may use raw pointers: `dream guide raw`.", [
        ("next: Ref<Node>?", "8 bytes, None is zero"),
        ("Cells.new(", "one check in `at`, none when a `Ref` is followed"),
        ("while rest is [_, ..]", "the last piece is shorter than a vector"),
        ("bytes.read(0)", "little endian on every machine"),
        ("Room.new()", "nothing is written yet"),
    ]),
    topic!("size", "small programs, and what the compiler leaves out of one", "\
A program holds only what `main` can reach; `--strip` leaves out names and lines too. `--small` prefers short code to fast code in the whole program, `@small` on the first line of a module
(after `@trusted`) only in that module: for menus, settings, reports and all that seldom runs, while the rest stays as fast as `-O` makes it. Functions of other modules that are spliced into it follow it. It never changes what a program does.
`@cold` above a function does the same for that function, which is then not laid into its callers, so a function that works for long does not carry it.
A handler that answers everything keeps everything alive that its answers use; a program with a smaller handler is smaller. A generic function is there once for every type it is used with, unless the code is the same.
In a program that is still too large, `--emit=asm` lists the functions with their code.", [
        ("@small", "on the first line, for the whole module"),
        ("@cold", "seldom called, never in a loop"),
    ]),
    topic!("raw", "raw pointers in modules marked `@trusted`", "\
Only a module whose first line is `@trusted` may use `ptr<T>`. The rest of the program cannot tell, and it stays safe as long as the conditions of the module hold. Every operation states what it needs, in words of
std.memory (`dream api ptr std.memory` lists all): `load` and `peek` need `ready(p, 1)`, `store` needs `inside(p, 1)`, `add(n)` needs `within(p, n)`, `free` needs `owned(p, n)`, `copy_from` needs `apart(a, b, n)`, a cast needs `aligned`.
The compiler tries to prove each one from `requires`, from the `invariant` of types and loops and from what was done before; E0714 names the ones it cannot. `--accept-assume` records
those in `dream.assume`, where a review sees them and a change is noticed; `--no-assume` or `--no-assume=MODULE` refuses a build that rests on them; `dream trust` counts them. Builds without `-O`, `dream test` and `--interp`
check bounds, lifetime, initialization and alignment while the program runs, also for memory of a `Vec` or a `String`; past its length but inside its room nothing is noticed. Memory of a `Heap` or an `Arena` that has ended is filled or closed
by `dream test` without `-O` on Linux and by `--interp` on every system, so a late use of it shows; elsewhere `dream test` does not do that. A type with a pointer in it cannot be built, copied or opened by other modules, stays in the region its
memory came from and on its thread; `impl Copy for X {}` makes it copyable, `invariant lasting(at, 1)` says that many of them may lead to one place, so that one made of another is no view of it, `@shared` lets threads share it, and `@exclusive` says that it changes only through `mut`, as a `Vec` does, so that it may keep what a `Ref` may not. The compiler proves that where each change goes through `mut` and each value has memory that was allocated for it alone; where a function does otherwise, E0714 names it. Use `std.refs` first: it is as fast and needs none of this.
A value that ends by itself, also one from `load`, gives its memory back to the `Alloc` it came from. `dispose(x)` of std.intrinsics ends one by hand and gives it to the `Alloc` in sight: nobody checks
that it came from there, that is a promise of your module. So let values end by themselves where you can.
An `Alloc` of your own (`impl Alloc for X`) is watched where a build has no `-O`: a block that is too small, handed out twice, not aligned, not carried over by `grow` or not zero after `alloc_zeroed` stops the program where the block is handed out, grown or given back.
What nobody sees, so that it is only your promise: that a method which frees takes `move self`, since views from `x.view()` may outlive a `fn end(self)` (a build without `-O` notices it when your module uses such a view); that nothing is written through one pointer while a view
made from another one, or by a method, still shows the place; that what is marked `@shared` is guarded: only a test in `every_order` under `dream test --orders` finds two threads that nothing orders; and that a declaration of C or an `asm` function is right.", [
        ("@trusted", "alone on the first line"),
        ("invariant owned(", "true whenever others see a Stack"),
        (".store(value)", "follows from `len < room` and the invariant"),
    ]),
    topic!("assembly", "what only C and assembly have: instructions, own symbols, code that is made", "\
Look first: the methods of numbers count, rotate and swap bits; `Simd` has the vector instructions that all machines share, `std.sync` the atomic ones and fences, `std.cpu` prefetch, pause and what the machine can do.
For the rest a module marked `@trusted` has `asm x64 fn`, `asm arm64 fn` and `asm riscv64 fn`: one function for a few instructions, assembled into its caller, no call and no fixed registers unless you name them. The compiler assembles by itself, in Intel's order on x64 and
the maker's own on arm64 and riscv64, and checks each operand. The parameters and results are the operands, by their names; a single result without a name is `result`; a result with the name of a parameter is the same register.
`a.d`, `a.w`, `a.b` are the lower 32, 16 and 8 bits on x64 and `v.x`, `v.y` parts of a vector, `a.w`, `v.4s`, `v.d[1]` those on arm64. `in rax` fixes a register, `changes rcx, a` lists what is lost. `const` parameters stand for numbers. Labels belong to the text, code cannot jump out of it.
`pure`: only registers, so equal calls are made once and unused ones never. `reads`: memory is read and not changed. Neither: all memory may change, and nothing is moved across it. The compiler checks both words, and all registers that are named or implied.
What it cannot check is what the instructions mean: a function that is not `pure` is an assumption, `agreed()`: build with `--accept-assume` once, which records it in `dream.assume`. Numbers, `bool`, `ptr<T>` and `Simd` are operands; `[T]`, `str` and `mut x: T` pass their address.
`@newer_cpu` before any function compiles it for processors with AVX2, AVX-512 and BMI2. It is called only where it is known that this is one: `if has_newer_cpu() { fast(xs) } else { slow(xs) }` with `std.cpu.has_newer_cpu`, which costs a load and a branch.
`foreign let count: u64 = 0` is a variable of the program, as `static` in C: `count()` is its address, a `ptr<u64>`; other languages need one, here a parameter, a service or a `Mutex` is nearly always better. `@thread` before it gives each thread one, `@align(64)` a line of the cache,
`pub` shows it to C with `extern` in the header, `@weak` lets a program that links the library define its own instead (also before `pub foreign fn`), `@section(\"name\")` puts it apart in a static library. `@at_load foreign fn start() {}` runs when the library is loaded, `@at_unload` when it goes.
`@bits(3) kind: u32` in a `foreign struct` is a bit field: `x.kind()` reads it, `x.set_kind(5)` changes it, `Name.new(kind: 5, ..)` fills all; a `ptr<T>?` in it begins as None. The name of a function of C is its address where a `foreign fn(..)` is wanted. A library that leaves its errors by `longjmp`, as libpng and Lua do, is called in `std.c.landing(buffer, || ..)`, which gives `Err(number)` then; what was allocated on the way is lost.
`std.code` runs code that is written while the program runs: `Code.from(bytes)?` is memory that is never writable and executable at once, `code.change(|to| ..)` writes, `let f: Entry<(i64, i64), i64> = code.entry(at)` and `f.call((1, 2))` call as C does.
`std.context` is for a library of coroutines: `Room.new(bytes)?` a stack, `room.begin(fn_addr(run), addr_of(run).address())` a flow of control that runs a closure without an end, `switch(from, to, value)` goes on there in a few nanoseconds, in the same thread. First see whether `yield` in a function `-> Iter<T>` or a task of `Io` does.
A collector that searches the stack asks `std.intrinsics.preserved_registers()` first: `[usize; PRESERVED]`, where a 0 may be an unused place. What a function further up holds across this call is there or on the stack; the stack of a task that waits holds all of its own.
Do not rely on it alone: the compiler may keep only an address made from that of the object, outside of it, so keep a list of roots too.
`dream build --emit=asm` shows what became of it, `dream explain E0908` what is refused.", [
        ("if on_arm() { sum_arm", "known while compiling: the other branch is gone"),
        ("in rdx", "where the processor puts the high half"),
        ("dec count", "why `changes` has it"),
    ]),
    topic!("foreign", "C libraries", "\
`foreign \"NAME\" { .. }` in a module marked `@trusted` declares what libNAME has (`foreign \"Metal.framework\"` a framework of macOS). Nobody checks a declaration against the library's header, so `dream.assume` records it as `agreed()`.
Calls need the service `Foreign`, unless the declaration says `needs ()` (pure) or names its own; one with `Io` may block, and other tasks run meanwhile. Wrap a library so that its users see no `ptr`: a `linear struct` for a handle, as examples/sqlite does.
Types: `c_int` is `i32`, `size_t` is `usize`, `char *` is `CStr` for text (a literal or `\"{text}\"` where it is passed) and `[u8]` with a length beside it for bytes; `WStr` is UTF-16 for Windows: a literal, or `utf16.to_wide(text)` with `WStr.ended`; a pointer that can be null is `ptr<T>?` or `CStr?`; `mut x: T` passes the
address of a variable, as `mut x` among the arguments of `...` does, `x: view T` one that C only reads, `out x: T` makes the call return what C stores there, `fails E when result < 0` turns an error code into an error (`Errno` reads errno). `struct`, `union` and
`enum Name: i32` lie as in C, `@packed` and `@flags` go before them; `let name: T` is a variable of C, `type Name` one known only by its address, as `view Name` or `ptr<Name>`.
`@optional` goes before a function that only newer systems have: `if newer() is Some(f) { f(1) }`.
A callback is a `foreign fn`, or a closure where C passes a pointer back: declare `f: fn(i32, user)` and `user` where that pointer is given. What a callback allocates ends with its call.
`pub foreign fn` is for C to call: `dream guide library`; `std.c.Library` loads one at run time.
Declared already, named as in their headers: `std.linux` (every call of the kernel: `ioctl(fd, TIOCGWINSZ, mut size)?`), `std.darwin` (libSystem of macOS), `std.win32`.
`--library-path=DIR` says where a library lies, `--rpath='$ORIGIN'` that it comes with the program.
Objective-C on macOS: `objc!` of `std.objc` declares classes:
`objc! { from \"Foundation.framework\" class NSFileManager { fn defaultManager() -> Own<NSFileManager>  @selector(\"removeItemAtPath:error:\") fn remove(self, path: view NSString) fails Problem } }`.
A method without `self` belongs to the class; without `@selector` the name and the names of the parameters after the first make the selector, and `fails Problem` adds `error:`. An object in hand is `Own<T>`, linear: `.get()` lends it for calls,
`.release()` ends it, `keep(view)` makes another one. `-> view T` is an object that `self` keeps alive. `fn(..)` is a block that runs during the call; `later fn(..)` one that runs after it: pass an object and a `foreign fn` that gets it first.
`protocol N { .. }` declares the methods of a delegate; `class N with State, Protocol { .. }` is a class made here, its methods are those of the struct `State` (`@ordered`, plain numbers), `N.new(State { .. })` makes an object. With
`owns State { fn new(..) .. }` the state may keep lists and texts. `@confined class`: one thread, no lock. `pool(|| ..)` is an autorelease pool.", [
        ("type Stream\n", ""),
        ("-> ptr<Stream>?", "None is the null pointer"),
        ("when result < 0", "then fails with what errno says"),
        ("out power: i32", "gives (f64, i32)"),
        ("format: CStr, ...", "takes any numbers and texts of C after it"),
        ("pub linear struct Scratch", "must be closed: forgetting it is an error"),
        ("\"{text}\", self.stream", "a zero is put behind the text, on the stack"),
        ("pub foreign fn downwards", "has the convention of C"),
    ]),
    topic!("library", "libraries for programs in other languages", "\
`dream build -O words.dream -o libwords.so` (`.a`, `.dylib` on macOS, `.dll` with its `.lib` for Windows, or `.lib`, `.a`, `.obj` to link into a program there, `.wasm` with `--target=wasm32-web`) makes a library of every `pub foreign fn` and the header `words.h`, which any language that can call C can use. Nothing has to be started or ended.
`foreign type Words { .. }` lives between the calls. C gets a pointer it cannot look into, `Words *`; each value has its own memory, which is the `Alloc` of the calls that change it, and all of it ends with the function that takes `move w: Words`. So nothing is allocated or freed by hand. Its fields own what they hold: `String`, not `str`.
A pointer that is null, was given back, belongs to another type or is in use by another call ends the program with the name of the function and of the parameter. Two calls with `w: view Words` may run at the same time.
`str` and `[T]` are a pointer and a length, as parameters and as results; a text is checked to be UTF-8. A result `String` or `Vec` stays with the value that is changed until the next call that gives one. What such a function allocates without a `foreign type` ends with its call.
`fails WordsError` becomes an `int32_t`: 0 when all went well, the number of the error in the header (`WordsError_Empty`), or -1 after a panic. The result goes to a last parameter `result`.
A panic in a function without `fails` ends the whole program with SIGABRT, as C has no other way out. In one with `fails` it ends the call: what the call changed is given up and answers -1 from then on until it is freed, everything else goes on. `on_panic(tell)` of `std.host` hands the text to a function of the host instead of printing it:
`pub foreign fn words_on_panic(tell: foreign fn(CStr)?) { on_panic(tell) }`. `on_output` gives it what `Out` and `Err` write, and `memory_from`, for a module marked `@trusted`, takes all memory from two functions of the host; the first call must be that one. In JavaScript every panic is thrown as `Panic`, and the instance is over: `start` makes another one.
A library changes no signal handler. A stack overflow and an access to foreign memory reach the handler of the host, or end the program when there is none.
The first call of a thread asks the system for the memory that the thread needs, and ends the program when there is none. `bool words_ready(void)`, which every library has under its own name, asks for it beforehand: after `true` no call of this thread needs more to begin until the thread ends, after `false` nothing is left behind and the host may ask again. Later questions take about a nanosecond, and a host may leave them out. A library that was asked stays loaded until the program ends. What a function allocates for its work is not part of it.
Helgrind and DRD of valgrind know the locks of pthread and not those of a library in Dream, so they call a race what is none as soon as two threads of the host call it. A file with these ten lines, given with `--suppressions=FILE`, leaves that out:
`{`, `words_helgrind`, `Helgrind:Race`, `obj:*/libwords.so`, `}` and `{`, `words_drd`, `drd:ConflictingAccess`, `obj:*/libwords.so`, `}`, each on a line of its own. It leaves out real races inside the library too, those of its `@trusted` modules; the ones of the host are still found.
A callback is a parameter `f: foreign fn(..) -> ..` with a `ptr<u8>` that is passed back to it; calling it is for a module marked `@trusted`.", [
        ("-> Words {", "`Words *words_new(void)`"),
        ("pub foreign fn words_add", "`int32_t words_add(Words *w, const char *word, size_t word_len, uint64_t *result)`"),
        ("w.counts.insert", "in the memory of `w`"),
        ("mut w: Words) -> String", "`w` keeps the text until the next one"),
        ("move w: Words", "gives all of its memory back"),
    ]),
    topic!("apps", "programs for iPhone and iPad", "\
`dream build -O --target=aarch64-ios-sim main.dream -o Name.app` writes a whole app, signed for the simulator (`xcrun simctl install booted Name.app` puts it there); `--target=aarch64-ios` is for devices, which want
the signature of a developer instead: `codesign -f -s IDENTITY --entitlements FILE Name.app`, with the provisioning profile inside as `embedded.mobileprovision`. An `Info.plist` beside main.dream adds keys or replaces the usual ones,
`icon.png` of 1024 by 1024 becomes the icon, and what else lies in Name.app is signed with it. The frameworks come from the SDK of Xcode; iOS 17.4 is the oldest system,
`ios_oldest = \"18.0\"` below `[program]` in `dream.toml` says a newer one and `ios_sdk = \"26.0\"` the SDK that UIKit goes by when it draws.
An app starts no processes and has no executable memory: E0907 names the call. `std.intrinsics.on_ios()` is known while compiling, so what stands behind it may be missing on the other systems.
UIKit is used through `std.objc` (`dream guide foreign`). It makes some objects itself, as the delegates of `UIApplicationMain`: `Name.class_with(State { .. })` gives such a class, and its objects begin with that state.
examples/marbles is an app with touch, Metal and sound.", [
        ("on_ios()", "false here"),
    ]),
    topic!("windows", "windows, keyboard, clipboard, drawing", "\
Windows are the package `ui`, which comes with the compiler: `dream add ui`. A program holds only what it uses of it: `ui.window` alone brings no fonts and nothing that draws. Where a desktop of Linux leaves the bar above a window to the program, its title stands there only if the program uses `Fonts`, `Screen.ask` or a menu.
`ui.window` has one service for windows of the system, `Screen`. A window is linear and belongs to the thread that opened it; a task waits in `Screen.next` while other tasks go on with files, timers and the network.
Nothing runs and nothing is drawn while nothing changes: a `Frame` comes only after `Screen.ask_frame`, when the screen takes it; asking again in each one makes a film. `Down` and `Up` are keys, `Text`, `Composing` and `Edit` are what the layout,
dead keys and input methods make of them; they come after `Screen.take_text(window, Some(caret))`. `Closing` is a wish: go on, `Screen.ask` first, or leave the loop. `Screen.describe` tells a screen reader what there is; it answers with `Act`.
`Screen.copy`, `paste`, `set_menus`, `pick_files`, `take_drops` and `drag` are what they are called. `FakeScreen` stands in for all of it in tests.
`ui.graphics` draws on every system: `gpu.begin().draw_picture(..)` gives a pass, and commands, passes and pictures are linear, so a pass that is not ended does not compile. `ui.fonts` lays out text in the fonts of the system,
`ui.paint` puts boxes, shadows and text into one pass. A game that wants the card and a window only adds the package `gpu`: `gpu.vulkan`, `gpu.metal` and `gpu.direct` (Direct3D 12) with compute and the shaders of each, `gpu.web` for WebGPU;
`gpu.layer(surface(window))`, with `ui.surface.surface`, joins them. `ui.pixels` draws without a GPU.
On Linux and Windows menus are their shortcuts only and screen readers hear nothing yet. examples/spineless/planner.dream uses all of it.", [
        ("provide Screen = fake.handler()", "without this line it is a real window"),
        ("Closing => return count", "`defer` closes the window"),
    ]),
    topic!("shaders", "programs for the graphics card", "\
A shader is a function with `@shader.kernel(N)`, `@shader.vertex` or `@shader.fragment` (`use std.shader`). Its name starts it, checked like a call: `gpu.run(moved.with(mut stars, ..))` runs a kernel, `gpu.draw(drawn.with(..),
glowing.with(..), 4, copies: n)` draws. In the package `gpu` (`dream add gpu`) these are functions of `gpu.web`, for the browser, and methods of a card in `gpu.vulkan`, `gpu.metal`.
Small arrays are the vectors: `+ - * /` go over them number by number, or with one number; `v.x`, `v.xy`, `c.rgb` name parts; methods are `dot length normalized mix smoothstep cross reflected`.
`std.matrix` has matrices. Both lie in buffers as on the processor.
A kernel runs once for each element of its first parameter that is one element of a buffer (`star: Star`, or `mut star: Star` to change it). `[T]` is a whole buffer, `Atomics<T>` one that all runs may change, `Picture` a texture,
`Numbers` one of whole numbers and `Shadow` one of depths (`sample`, `texel`, `gather`, `compare`); other types are values. Name `At`, `Corner` (vertex and instance) or `Pixel` first if the function needs them.
An index out of a buffer needs no check if its type says how far it goes: `struct LightAt` with `at: u32` and `invariant at < 256`, for lights in `[[Light; 256]]`, read by `lights[0][near.at]`. Such an item is one integer of
at most 32 bits that may be 0, checked or proved where it is built.
A few masked cells, `cells[i] & 1`, are added up without an overflow check.
Divide before a loop: a division stays in it.
A vertex function gives `Placed { at, seen }`, its fragment function gets `seen` and gives `[f32; 4]`, `[f32; 3]` or an `Option`: None leaves the pixel.
A struct with a field for each texture draws into several at once (`draw_all`), `[u32; 4]` into whole numbers; a field `far: shader.Depth` sets the depth. `Flat` hands on an `f32` that is not blended between the corners.
Runs that work together take `group: Group<N>` first. `group.each(|k| ..)` is done by every lane `k` (`k.index` counts in the group, `k.run` over all, `k.part_of(values, 4)` are its values) before it goes on.
`sum`, `fold`, `scan`, `any`, `all`, `first` and `count` join what the lanes gave; `share`, `tally` and `deal` make memory that the group reads after that step. Results go to places of a `Scatter<T>` that tell the runs
apart: `out.put(k.run, x)`, `out.put(k.run * 4 + i, x)` with `i < 4`. `sorted` and `packed` put items in order in a group, and their `move_to(starts, out.len(), |place, x| out.put(place, x))` writes them. `at.seats(starts, counts)` gives each item a place in
its cell: `put(cell, out, x)`, where `counts` holds the items of a cell and counts down to 0. No step sees half of another, and
`Group.of(i, n)` runs the same kernel on the processor.
Overflow, bad indices and `panic` stop a shader, and the program panics with the place. Only the pixel stays as it was, and nothing is said, for vertex functions in browsers, fragment functions that may give None and, with `-O`,
all fragment functions in browsers and all that draws on Metal. The first use of a shader compiles it, for milliseconds; `gpu.prepare<moved>()` and
`gpu.prepare_paint<drawn, glowing>(blend: Over)`, set like `paint`, do that earlier, beside the program; `gpu.preparing()` counts what is left. Texts, services and allocation are errors at compile time.", [
        ("use gpu.web as gpu", "gpu.vulkan and gpu.metal have the same as methods"),
        ("away.dot(away)", "a method of arrays"),
        ("stars[c.instance]", "any unsigned number is an index"),
        ("[..at, 0.0, 1.0]", "one array put into another: four numbers"),
        ("counts.at((values", "checked: 256 places are needed"),
        ("counted.code().troubles", "what can stop it"),
    ]),
    Topic {
        name: "packages",
        title: "code shared between programs, versions, what a package may do",
        text: "\
A package is a folder with `dream.toml` (`[package]` with `name` and `version`) and `src/NAME.dream`; `dream new --package NAME` writes one. A program lists what it uses in a
`dream.toml` of its own, below `[dependencies]`; `dream add` does it and never needs an account or a registry:
  dream add html                       a package that comes with the compiler: actor, device, gpu, html, http, regex, sql, systemlog,
                                       terminal, tls, ui (experimental), walk, watch, web
  dream add ../numbers                 a folder, edited together with the program
  dream add https://host/json          a git repository, held at one commit; `dream update` takes the newest version of the same line
Then `use json` or `use json.{parse, Value}`. Other modules of a package (`src/json/raw.dream`) are private unless `public = [\"json\", \"json.raw\"]` stands below `[package]`.
A package sees std, itself and what it lists, never the program. `dream.lock` holds the hash of every file and belongs into the repository.
What a package does that its signatures do not show, or that reaches the system, is accepted once: `dream trust` lists it, `dream trust --accept json` writes it into `dream.lock`. A
version that wants more does not build until that is accepted too (E0723): read what it names before you accept it.
Many packages and programs in one repository are a workspace: `[workspace]` with `members = [\"packages\", \"apps\"]` in the `dream.toml` at the root (without `members` all folders below).
`[program]` in the `dream.toml` of a program says `target = \"wasm32-web\"`, or `macos_sdk = \"26.0\"`, the SDK AppKit goes by when it draws windows, and `macos_oldest = \"15.0\"`.
There every member writes `use json` for a package beside it and lists nothing; what comes from outside is listed once, below `[dependencies]` at the root, with one `dream.lock`. At the root
`dream check .`, `test .`, `build .`, `fmt .`, `compare` are about all members, `dream test json apps/shop` about some, `dream run shop` runs one. Only what an edit reaches is done again.
`dream test --packages` runs the tests of all fetched packages. `dream compare` in the folder of a package says which changes since its last version tag break its users, and the number that follows.",
        program: include_str!("../../../tests/run/packages/a_list_of_names.dream"),
        notes: &[("use html.{html, Html}", "after `dream add html`: `{name}` is written so that it stays text"), ("Out.println(page", "")],
        session: "",
    },
    topic!("macros", "derive, JSON, compile-time code, macros", "\
`comptime f(x)` and `const` run ordinary functions while compiling. A macro gets the tokens between its braces and returns code; `quote` builds it and `$name` or `$(expr)`
fills in; `$$name` is left to a `quote` inside the `quote`. A macro with `args: Tokens, item: Item` is an attribute, `@name(args)` above a function, type, `impl`,
service or method: with `-> Code` it adds items beside it, with `-> Item` it returns what stands there instead (`item.with_body(..)`, `item.add_field(..)`).
`a + b` and `pieces.join(\"\")` join text: the tokens of one and then those of the next. `$sum * 2` and `tests.join(\"&&\")` join values: `a + b` gets the brackets it needs there, and `quote { $sum }` makes a value of a piece.
`Module.here().marked(\"name\")` lists what has the attribute. `Module.here().uses()` lists what `use` brings: a name, its module, the item there, and whether it is `pub`. `file_text! { \"data/names.txt\" }`, `file_bytes!` and `Package.text(path)` read files of the package while compiling.
`Package.tokens(path)` gives a `Parser` the tokens of a file and `Tokens.of(text, at)` those of a text, where `Package.place(path)` is the place of the whole file: mistakes are then told in the line of that file.
An error in generated code names the call, the generated line and where the macro writes it. `dream expand FILE` shows all of it. `@format` above a macro says that its calls hold ordinary code, which `dream fmt` lays out; for other calls: `dream guide format`. Macros come last: a function
is nearly always enough. More: `dream api Item Module Package Tokens Parser Code`.", [
        ("let p: Point = parse(", "JSON into any type that derives Json"),
    ]),
    topic!("format", "how `dream fmt` lays out the calls of a macro", "\
`@format` above a macro says that its calls hold ordinary code. `@format(lines)` names a function of the same file that lays them out: it gets the tokens between the braces and
the columns there are, and returns the lines, which `dream fmt` then indents. It runs while formatting, so it has no services.
`input.breaks(i)` counts the line breaks before token `i`, `input.comments(i)` lists the comments before it; `i == input.len()` is what follows the last token. `input[i].raw` is a token as it is written.
`input[a..b].laid_out(width, indent: 4)` is a piece of ordinary code (an expression, statements, the head of an `if`) as `dream fmt` lays it out; one that it cannot read comes back as it is written.
What comes back has to be the same tokens, with the same comments between them, and laid out again it has to stay the same. A macro sees whether two tokens touch (`a-b` and `a - b`), so two that touched
still have to touch, and two that stood apart still have to stand apart; a blank may become a line break, which is yours to keep where the macro asks for `nl`. Only what goes through `laid_out` or `spaced_freely()` is free of that: call the second for what means the same either way.
Where the function breaks these rules, fails or takes too long, the call stays as it is and a note says why. A program never depends on it: outside of `dream fmt` nothing can ask for blanks and comments.", [
        ("let input = whole.spaced_freely()", "blanks mean nothing between tags"),
        (".laid_out(", "what stands in `{ }` is ordinary code"),
    ]),
];

pub const PROGRAM: Topic = topic!("program", "a whole program", "", [
    ("impl Display for LineError", "how `{e}` prints it"),
    ("amount: i64 = 0", "a default: may be left out of `Stats {}`"),
    ("fn add(mut self", "`self` reads, `mut self` changes, `move self` takes"),
    ("-> f64 { self", "the last expression is the result"),
    ("line.split_once(' ') else", "an Option: the block gives a value or leaves"),
]);

const IN_OVERVIEW: &[&str] = &["collections", "text"];

fn shown(t: &Topic) -> String {
    let mut out = String::new();
    for line in t.program.lines() {
        out += line;
        if let Some((_, note)) = t.notes.iter().find(|(place, note)| !note.is_empty() && line.contains(place)) {
            out += &format!("  // {note}");
        }
        out.push('\n');
    }
    for line in t.session.lines().filter(|l| !l.starts_with("--- ")) {
        out += &line.strip_prefix("$ ").map_or(format!("{line}\n"), |l| format!("\n$ dream {l}\n"));
    }
    out
}

fn overview() -> String {
    let mut out = START.to_owned() + "A WHOLE PROGRAM\n" + &shown(&PROGRAM) + "\n" + RULES + "LISTS, MAPS, ITERATORS, TEXT\n";
    for t in TOPICS.iter().filter(|t| IN_OVERVIEW.contains(&t.name)) {
        out += &shown(t);
    }
    out += "\nINSTEAD OF .. WRITE\n";
    for h in ITEMS.iter().chain(STATEMENTS) {
        out += &format!("{}  ==>  {}\n", h.wrong, h.right);
    }
    out += "\nTOPICS (`dream guide TOPIC`)\n";
    for t in TOPICS {
        out += &format!("  {}: {}\n", t.name, t.title);
    }
    out
}

pub fn run(name: Option<&str>) -> ExitCode {
    let text = match name {
        None => overview(),
        Some("all") => TOPICS.iter().fold(overview(), |out, t| out + "\n" + &t.title.to_uppercase() + "\n" + t.text + "\n\n" + &shown(t)),
        Some(name) => match TOPICS.iter().find(|t| t.name == name).or_else(|| TOPICS.iter().find(|t| t.title.split([',', ' ']).any(|w| w.eq_ignore_ascii_case(name)))) {
            Some(t) => format!("{}\n{}\n\n{}", t.title.to_uppercase(), t.text, shown(t)),
            None => {
                let mut closest = Closest::new(name);
                TOPICS.iter().for_each(|t| closest.offer(Symbol::intern(t.name)));
                let names: Vec<&str> = TOPICS.iter().map(|t| t.name).collect();
                let guess = closest.get().map_or(String::new(), |c| format!("did you mean `{c}`? "));
                diagnostics::failure(&format!("the guide has no topic `{name}`; {guess}topics: {}; `dream api --search {name}` searches std", names.join(" ")));
                return ExitCode::from(EXIT_FAILURE);
            }
        },
    };
    diagnostics::print_text(&text)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn notes_have_a_place_and_texts_stay_short() {
        for t in TOPICS.iter().chain([&PROGRAM]) {
            for (place, _) in t.notes {
                assert_eq!(t.program.matches(place).count(), 1, "{}: `{place}`", t.name);
            }
            assert!(t.text.len() + t.program.len() + t.session.len() < 5000, "{}", t.name);
        }
        assert!(overview().len() < 12_500, "{} bytes are more than 4,000 tokens", overview().len());
    }
}
