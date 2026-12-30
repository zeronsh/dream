#![cfg(any(target_os = "linux", target_os = "freebsd"))]

use std::path::Path;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

fn at_once() -> usize {
    std::thread::available_parallelism().map_or(1, |n| n.get()).div_ceil(4)
}

fn orders(file: &str, more: &[&str]) -> (String, bool) {
    orders_up_to(None, file, more)
}

fn orders_up_to(most: Option<u32>, file: &str, more: &[&str]) -> (String, bool) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let o = Command::new(env!("CARGO_BIN_EXE_dream"))
        .args(["test", "--cache", env!("CARGO_TARGET_TMPDIR")])
        .args(more)
        .arg(file)
        .envs(most.map(|n| ("DREAM_ORDERS_AT_MOST", n.to_string())))
        .current_dir(root)
        .env_remove("DREAM_DIAGNOSTICS")
        .output()
        .unwrap();
    (
        String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned(),
        o.status.success(),
    )
}

#[test]
fn every_order_is_looked_at_once() {
    let (said, passed) = orders("tests/orders/right.dream", &["--orders"]);
    assert!(passed && said.contains("10 passed, 0 failed"), "{said}");
    for wanted in [
        "two that add: all 2 orders",
        "four that add: all 24 orders",
        "one of both came first: all 3 orders",
        "what it stands for: all 2 orders",
        "under a lock: all ",
        "touch different things: all 2 orders",
        "read again and again: all 5 orders are right",
        "fail one after the other: all 13 orders are right",
        "read by one step of a loop: all 3 orders that read an outdated value at most twice in a row are right",
    ] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
}

#[test]
fn what_nobody_waits_for_any_more_is_given_back_once_in_every_order() {
    let (said, passed) = orders("tests/orders/what_nobody_waits_for_any_more.dream", &["--orders"]);
    assert!(passed && said.contains("15 passed, 0 failed"), "{said}");
    for wanted in ["scope_late: all ", "each_late: all ", "cancelled_scope: all ", "cancelled_each: all ", "send_together: all "] {
        let count = said.split_once(wanted).and_then(|(_, rest)| rest.split(' ').next()?.parse::<u32>().ok());
        assert!(count.is_some_and(|n| n > 1), "{wanted}\n{said}");
    }
}

#[test]
fn random_programs_have_as_many_orders_as_the_model_of_memory_allows() {
    let (said, passed) = orders("tests/orders/counted.dream", &["--orders"]);
    assert!(passed && said.contains("60 passed, 0 failed"), "{said}");
    let lines: Vec<_> = said
        .lines()
        .filter_map(|l| l.split_once(" orders: all "))
        .collect();
    assert_eq!(lines.len(), 60, "{said}");
    for (name, found) in lines {
        let wanted = name.rsplit(' ').next().unwrap();
        assert!(
            found.starts_with(&format!("{wanted} orders are right")),
            "{name}: {found}"
        );
    }
}

#[test]
fn orders_that_fail_are_found_and_shown_step_by_step() {
    let (said, passed) = orders("tests/orders/wrong.dream", &["--orders"]);
    assert!(!passed && said.contains("0 passed, 8 failed"), "{said}");
    for wanted in [
        "FAILED both think that they came first\n",
        "text.peek() == 7\n    left:  0",
        "sum.load() == 2\n    left:  1",
        "threads wait for each other's locks in a ring",
        "all threads wait and none of them can go on",
        "and nothing orders the two:\n  tests/orders/wrong.dream:77",
        "  thread 1  sleeps\n",
        "goes on with task 2   tests/orders/wrong.dream:91",
        "expected got == 1\n    left:  2",
    ] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
}

#[test]
fn cores_that_choose_by_themselves_are_not_called_right() {
    let (said, passed) = orders("tests/orders/cores.dream", &["--orders"]);
    assert!(!passed && said.contains("1 passed, 3 failed") && !said.contains("panic"), "{said}");
    assert!(said.contains("tasks of one thread: all 4 orders are right"), "{said}");
    assert_eq!(said.matches("not every order can be tried: provide a `TaskIo` in this test").count(), 3, "{said}");
    let (said, passed) = orders("tests/orders/cores.dream", &[]);
    assert!(passed && said.contains("5 passed, 0 failed"), "{said}");
}

#[test]
fn orders_without_an_end_are_told() {
    let (said, passed) = orders("tests/orders/endless.dream", &["--orders"]);
    assert!(!passed && said.contains("2 passed, 2 failed"), "{said}");
    for wanted in [
        "FAILED waits inside of a loop that has seen something old\nan order of the steps fails, the 1. that was tried: all threads wait and none of them can go on\n",
        "FAILED never stops to count\nno order of the steps came to an end: each was left after 4000 steps\n",
        "sometimes counts without end: all 1 orders are right, left out 1 that had not ended after 4000 steps (",
        "looks at two places in turn: all 1 orders are right (",
    ] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
    }
    let (said, _) = orders("tests/orders/endless.dream", &["--orders", "--json"]);
    assert!(
        said.contains(r#"{"test":"sometimes counts without end","orders":1,"all":false,"#) && said.contains(r#","without_end":1}"#),
        "{said}"
    );
}

#[test]
fn orders_are_told_as_json() {
    let (said, passed) = orders("tests/orders/right.dream", &["--orders", "--json"]);
    assert!(
        passed && said.lines().all(|l| l.starts_with('{') && l.ends_with('}')),
        "{said}"
    );
    assert!(
        said.contains(r#"{"test":"four that add","orders":24,"all":true,"runs":"#)
            && said.contains(r#"{"test":"four that add","passed":true}"#),
        "{said}"
    );
}

#[test]
fn tests_with_orders_run_once_without_the_option() {
    let (said, passed) = orders("tests/orders/right.dream", &[]);
    assert!(passed && said.contains("11 passed, 0 failed"), "{said}");
}

#[test]
fn what_std_does_without_locks_is_right_in_all_orders() {
    let desk = "packages/actor/src/actor/desk";
    let files = [
        (desk, "two who post at one desk", 0, 340_000),
        (desk, "letters of two threads through one place", 0, 300_000),
        (desk, "a close while others wait", 0, 670_000),
        (desk, "", 4, 50_000),
        ("std/cores", "", 22, 8_000_000),
        ("std/alloc", "", 12, 8_000_000),
        ("tests/orders/blocks_that_grow", "", 1, 8_000_000),
        ("tests/orders/blocks_that_come_back", "", 3, 8_000_000),
        ("tests/orders/pool_that_rests", "", 0, 300_000),
        ("tests/orders/loops_that_are_short", "", 0, 20_000),
        ("std/lock", "", 5, 400_000),
        ("std/crew", "", 1, 8_000_000),
        ("std/cells", "", 1, 8_000_000),
        ("std/thread", "", 6, 8_000_000),
        ("packages/walk/src/walk", "", 2, 8_000_000),
        ("std/task", "", 3, 8_000_000),
        ("tests/orders/channels/channels", "", 9, 8_000_000),
    ];
    let next = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..at_once() {
            s.spawn(|| {
                while let Some((file, test, whole, most)) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let name = format!("{file}.dream");
                    let (said, passed) = orders_up_to(Some(*most), &name, &["--orders=0", test][..1 + !test.is_empty() as usize]);
                    assert!(passed && said.contains(" 0 failed") && !said.lines().any(|l| l.starts_with("0 passed")), "{file}\n{said}");
                    assert_eq!(said.matches(": all ").count(), *whole, "{file}\n{said}");
                    let looked_at: u32 = said.lines().filter_map(|l| l.split_once(": the first ")?.1.split(' ').next()?.parse::<u32>().ok()).sum();
                    assert!(*whole > 0 || looked_at >= *most, "{file}, {test}: {looked_at} of {most}\n{said}");
                }
            });
        }
    });
}

const MISTAKES: [(&str, &str, &str, &str, &str); 54] = [
    (
        "std/alloc",
        "all orders of two threads that give blocks back",
        "            let (was, is_in) = atomic_cas(all, next, at)\n",
        "            let (was, is_in) = (atomic_load(all), true)\n            atomic_store(all, at)\n",
        "c == a",
    ),
    (
        "std/alloc",
        "all orders of two threads that give blocks back",
        "        var at = atomic_xchg(addr_of(self.came_back), 0usize)\n",
        "        var at = atomic_load(addr_of(self.came_back))\n        atomic_store(addr_of(self.came_back), 0usize)\n",
        "c == a",
    ),
    (
        "std/alloc",
        "a block grows while another thread gives one back",
        "    take_turn(shared.turn())\n    var kept = 0usize\n    if shared.counts().peek().kept > KEPT_TO_GROW {\n        kept = shared.larger(bytes)\n    } else if lifts_pages() && bytes > LARGEST_KEPT {\n        shared.learn(bytes)\n    }\n    end_turn(shared.turn())\n",
        "    var kept = 0usize\n    if shared.counts().peek().kept > KEPT_TO_GROW {\n        kept = shared.larger(bytes)\n    } else if lifts_pages() && bytes > LARGEST_KEPT {\n        shared.learn(bytes)\n    }\n",
        "nothing orders the two",
    ),
    (
        "std/alloc",
        "all orders of a thread that takes what another sweeps",
        "            atomic_store(addr_of(stock.place().first), 0)\n            let told",
        "            let told",
        "holds(",
    ),
    (
        "std/alloc",
        "all orders of a thread that leaves an arena while another sweeps it",
        "        take_long_turn(turn)\n        let first = self.table.peek().first\n",
        "        let first = self.table.peek().first\n",
        "nothing orders the two",
    ),
    (
        "std/alloc",
        "all orders of a thread that leaves its store while two come",
        "        take_long_turn(turn)\n        let at = first.load()\n",
        "        let at = atomic_load(first)\n        take_long_turn(turn)\n",
        "nothing orders the two",
    ),
    (
        "std/alloc",
        "all orders of an arena that ends while a thread leaves it",
        "    take_long_turn(turn_of_arenas())\n    let (next, previous)",
        "    let (next, previous)",
        "nothing orders the two",
    ),
    (
        "std/thread",
        "rooms that are taken and given back",
        "atomic_put(count, count.load() - 1)",
        "count.store(count.load() - 1)",
        "nothing orders the two",
    ),
    (
        "std/thread",
        "threads that nobody waits for",
        "atomic_peek(room.words().add(HOLDERS_WORD).cast<u32>())",
        "room.words().add(HOLDERS_WORD).load()",
        "nothing orders the two",
    ),
    (
        "std/sync",
        "rooms that are taken and given back",
        "if atomic_change<u32, SWAP, 2>(at, 0) == 2 {",
        "if atomic_change<u32, SWAP, 2>(at, 0) == 1 {",
        "all threads wait",
    ),
    (
        "std/sync",
        "rooms that are taken and given back",
        "if atomic_change<u32, SWAP, 2>(at, 0) == 2 { futex_wake(at, 1) }",
        "atomic_put(at, 0u32)\n    futex_wake(at, 1)",
        "nothing orders the two",
    ),
    (
        "std/lock",
        "a value that is not made at first",
        "atomic_store(addr_of(self.cradle.place().maker), 0usize)\n",
        "\n",
        "asked for by the code that makes it",
    ),
    (
        "std/lock",
        "a change and a read",
        "            has_looked = true\n            atomic_sub(looking, ONE_LOOKS)\n",
        "            has_looked = true\n",
        "all threads wait and none of them can go on",
    ),
    (
        "std/lock",
        "a change and a read",
        "who & ONE_LOOKS != 0 && passed",
        "passed",
        "all threads wait and none of them can go on",
    ),
    (
        "std/lock",
        "a change that waits until it can be made",
        "            if is_looking { atomic_sub(looking, ONE_LOOKS) }\n",
        "",
        "all threads wait and none of them can go on",
    ),
    (
        "std/lock",
        "two changes",
        "let left = atomic_change<u32, SUBTRACT, RELEASE>(state, CHANGED_BY_ONE) - CHANGED_BY_ONE\n",
        "let left = state.load() - CHANGED_BY_ONE\n        state.store(left)\n",
        "nothing orders the two",
    ),
    (
        "std/crew",
        "two that drop in",
        "    atomic_store(addr_of(inbox_at(at).place().asleep), how)\n    if atomic_load(addr_of(inbox_at(at).place().first)) == 0 { return true }",
        "    if atomic_load(addr_of(inbox_at(at).place().first)) == 0 {\n        atomic_store(addr_of(inbox_at(at).place().asleep), how)\n        return true\n    }",
        "all threads wait",
    ),
    (
        "std/cells",
        "a loop ends and others give up what it left",
        "        let before = atomic_load(returned)\n        addr_of(cell_at(cell).place().next).store(before)\n        if atomic_cas(returned, before, cell).1 { break }\n    }\n    if atomic_add(addr_of(block.place().debt), -1isize) == 1 {",
        "        let before = atomic_load(returned)\n        addr_of(cell_at(cell).place().next).store(before)\n        if atomic_cas(returned, before, cell).1 { break }\n    }\n    if atomic_add(addr_of(block.place().debt), -1isize) < ALIVE / 2 {",
        "memory is used after it was given back",
    ),
    (
        "packages/actor/src/actor/mail",
        "an answer to an asker that may have gone",
        "if !atomic_cas(state, OPEN, FILLING).1 {",
        "if atomic_load(state) != OPEN {",
        "",
    ),
    (
        "packages/actor/src/actor/mail",
        "letters of two threads through one place",
        "        leave(side)\n        enter(other)\n        leave(other)\n",
        "        leave(side)\n",
        "all threads wait",
    ),
    (
        "packages/actor/src/actor/mail",
        "letters of two threads through one place",
        "        atomic_publish(addr_of(side.place().turn), 0u32)\n",
        "        atomic_put(addr_of(side.place().turn), 0u32)\n",
        "nothing orders the two",
    ),
    (
        "packages/actor/src/actor/desk",
        "two who post at one desk",
        "    if posted == 0 { call_clerk(d) }\n",
        "\n",
        "all threads wait",
    ),
    (
        "packages/actor/src/actor/desk",
        "a line that is handed to a clerk who goes",
        "    let is_open = d.peek().is_open\n",
        "    let is_open = true\n",
        "all threads wait",
    ),
    (
        "std/thread",
        "a round of the pool",
        "    if atomic_load(sleeping) > 0 { futex_wake(round, WOKEN_BY_ONE) }",
        "    if sleeping.load() > 0 { futex_wake(round, WOKEN_BY_ONE) }",
        "nothing orders the two",
    ),
    (
        "packages/walk/src/walk",
        "a queue that others take from",
        "    unlock(q)\n    item\n}\n\nfn take_first",
        "    item\n}\n\nfn take_first",
        "all threads wait",
    ),
    (
        "packages/walk/src/walk",
        "two workers leave the folders they share",
        "        atomic_add(addr_of(node.place().users), 1u32)\n        self.here = node.address()",
        "        self.here = node.address()",
        "expected right.peek().users == 1",
    ),
    (
        "std/cores",
        "an owner that waits while the last of its group end",
        "    var at = atomic_xchg(addr_of(p.place().done), 0usize) & DONE_MASK\n",
        "    var at = atomic_load(addr_of(p.place().done)) & DONE_MASK\n    atomic_store(addr_of(p.place().done), 0usize)\n",
        "",
    ),
    (
        "std/cores",
        "an offer that is put out while a core falls asleep",
        "    atomic_store(addr_of(w.place().top), top + 1)\n",
        "    atomic_publish(addr_of(w.place().top), top + 1)\n",
        "all threads wait",
    ),
    (
        "std/cores",
        "an offer that its owner takes back while others want it",
        "    if !atomic_cas(slot, o.address(), 0usize).1 { return false }\n",
        "    if atomic_load(slot) != o.address() { return false }\n    atomic_store(slot, 0usize)\n",
        "",
    ),
    (
        "std/cores",
        "an owner that waits while the last of its group end",
        "if before >> COUNT_SHIFT == 1 { unpark(owner) }",
        "if before >> COUNT_SHIFT == 2 { unpark(owner) }",
        "all threads wait",
    ),
    (
        "std/cores",
        "two cores while one is given a task",
        "while atomic_load(bell) != AWAKE && !has_reason(w, f) {",
        "while atomic_load(bell) != AWAKE {",
        "all threads wait",
    ),
    (
        "std/cores",
        "a task for a core whose worker does not come",
        "        lay(f, core, at)\n        mark(f, core)\n",
        "        lay(f, core, at)\n",
        "all threads wait",
    ),
    (
        "std/cores",
        "two cores while one is given a task",
        "    if was_searching { atomic_sub",
        "    addr_of(w.place().is_searching).store(false)\n    if was_searching { atomic_sub",
        "nothing orders the two",
    ),
    (
        "std/cores",
        "a thread outside that wakes a task of cores that end",
        "    atomic_add(visitors, 1u32)\n    atomic_store(owner, 0usize)\n",
        "    atomic_store(owner, 0usize)\n    atomic_add(visitors, 1u32)\n",
        "memory is used after it was given back",
    ),
    (
        "std/cores",
        "a file that is ready while a task finds it empty",
        "(before +% ONE_EDGE) | marks",
        "before | marks",
        "",
    ),
    (
        "std/cores",
        "tasks that are woken together while a core falls asleep",
        "    ask_for_help(f, w.peek().index)\n}\n\nfn call_worker(",
        "    mark(f, w.peek().index)\n}\n\nfn call_worker(",
        "all threads wait",
    ),
    (
        "std/alloc",
        "two threads that tell the book",
        "atomic_add(addr_of(book.place().held), held)\n",
        "atomic_put(addr_of(book.place().held), atomic_peek(addr_of(book.place().held)) +% held)\n",
        "is_balanced()",
    ),
    (
        "std/alloc",
        "gives back what another took",
        "let used = held -% (kept -% counts.peek().told_kept)\n",
        "let used = held\n        if held as isize < 0 { return }\n",
        "is_balanced()",
    ),
    (
        "std/alloc",
        "a peak that two threads see grow old",
        "atomic_xchg(all_taken, 0usize) / TIMES_REMEMBERED > limit",
        "atomic_xchg(all_taken, 0usize) < usize.MAX",
        "book.most_before",
    ),
    (
        "std/alloc",
        "make a peak together",
        "raise(most, in_use)",
        "if (before as isize) < in_use as isize { atomic_put(most, in_use) }",
        "50.mib",
    ),
    (
        "std/alloc",
        "goes from one thread to another",
        "        begin_account()\n    }\n    cache_here()",
        "    }\n    cache_here()",
        "is_balanced()",
    ),
    (
        "std/alloc",
        "when it rests is no longer held",
        "            tell_of_rest(own)\n",
        "",
        "held == 0",
    ),
    (
        "std/cores",
        "while its core gives back what it keeps",
        "while atomic_load(bell) != AWAKE && !has_reason(w, f) {\n        let limit",
        "while atomic_load(bell) != AWAKE {\n        let limit",
        "all threads wait",
    ),
    (
        "std/task",
        "written before a message",
        "atomic_observe(number) == place + FILLED",
        "atomic_peek(number) == place + FILLED",
        "nothing orders the two",
    ),
    (
        "std/task",
        "written before a place became free",
        "atomic_observe(number) == place {",
        "atomic_peek(number) == place {",
        "nothing orders the two",
    ),
    (
        "std/task",
        "written before a message",
        "place + FILLED)\n                    if mark != 0 { call(next) }\n",
        "place + FILLED)\n",
        "all threads wait",
    ),
    (
        "std/task",
        "written before a place became free",
        "self.state.peek().lap)\n                    if mark != 0 { call(next) }\n",
        "self.state.peek().lap)\n",
        "all threads wait",
    ),
    (
        "std/task",
        "two messages through one place",
        "if !is_empty || now & CLOSED != 0 {",
        "if now & CLOSED != 0 {",
        "all threads wait",
    ),
    (
        "std/task",
        "written before a place became free",
        "now & CLOSED != 0 || now & ~MARKS != full",
        "now & CLOSED != 0",
        "all threads wait",
    ),
    (
        "std/task",
        "closes behind its last message",
        "let receivers = all_in(line_of(self.receivers()))",
        "let receivers = 0usize",
        "all threads wait",
    ),
    (
        "std/task",
        "closes behind its last message",
        "atomic_replace<usize, 1>(at, now, now | HELD)",
        "atomic_replace<usize, 0>(at, now, now | HELD)",
        "nothing orders the two",
    ),
    (
        "std/task",
        "two messages through one place",
        "atomic_replace<usize, 1>(sent, at,",
        "atomic_replace<usize, 0>(sent, at,",
        "nothing orders the two",
    ),
    (
        "std/task",
        "written before a message",
        "{ 0 } else { AWAITED }",
        "{ 0 } else { 0 }",
        "all threads wait",
    ),
    (
        "std/task",
        "one waits alone",
        "atomic_observe(addr_of(self.state.place().unmarked)) != 0",
        "false",
        "",
    ),
];

fn copy_folder(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for path in std::fs::read_dir(from).unwrap().map(|e| e.unwrap().path()) {
        let place = to.join(path.file_name().unwrap());
        if path.is_dir() { copy_folder(&path, &place) } else { _ = std::fs::copy(&path, &place).unwrap() }
    }
}

fn missed(copy: &Path, (file, test, right, wrong, wanted): (&str, &str, &str, &str, &str)) -> Option<String> {
    let name = format!("{file}.dream");
    let place = copy.join(&name);
    let text = std::fs::read_to_string(&place).unwrap();
    assert!(text.contains(right), "{file}: {right}");
    std::fs::write(&place, text.replacen(right, wrong, 1)).unwrap();
    let o = Command::new(env!("CARGO_BIN_EXE_dream"))
        .args(["test", "--orders=0", "--cache", env!("CARGO_TARGET_TMPDIR")])
        .env("DREAM_ORDERS_AT_MOST", "8000000")
        .arg(if test.starts_with("a block grows") { copy.join("grow.dream") } else if file == "std/task" { copy.join("channels/channels.dream") } else { copy.join(if file == "std/sync" { "std/thread.dream" } else { &name }) })
        .arg(test)
        .env("DREAM_STD", copy.join("std"))
        .env("DREAM_PACKAGES", copy.join("packages"))
        .env_remove("DREAM_DIAGNOSTICS")
        .output()
        .unwrap();
    std::fs::write(&place, text).unwrap();
    let said = String::from_utf8_lossy(&o.stderr);
    let is_found = !o.status.success() && said.contains("an order of the steps fails") && said.contains(wanted);
    (!is_found).then(|| format!("{file}, {test}: {wrong}\n{}\n{said}\n{}\n", o.status, String::from_utf8_lossy(&o.stdout)))
}

#[test]
fn mistakes_in_what_std_does_without_locks_are_found() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let next = AtomicUsize::new(0);
    let missed: Vec<String> = std::thread::scope(|s| {
        let work = |worker: usize| {
            let copy = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("orders-std-{worker}"));
            let _ = std::fs::remove_dir_all(&copy);
            ["std", "packages"].iter().for_each(|d| copy_folder(&root.join(d), &copy.join(d)));
            std::fs::copy(root.join("tests/orders/blocks_that_grow.dream"), copy.join("grow.dream")).unwrap();
            copy_folder(&root.join("tests/orders/channels"), &copy.join("channels"));
            std::fs::write(copy.join("dream.toml"), "[workspace]\nmembers = [\"packages\"]\n").unwrap();
            std::iter::from_fn(|| MISTAKES.get(next.fetch_add(1, Ordering::Relaxed))).filter_map(|m| missed(&copy, *m)).collect::<Vec<_>>()
        };
        let all: Vec<_> = (0..at_once()).map(|worker| s.spawn(move || work(worker))).collect();
        all.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    assert!(missed.is_empty(), "{}", missed.concat());
}

#[test]
fn what_a_lock_does_on_macos_is_right_in_every_order() {
    const ONLY_THERE: &str = "if on_macos()";
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let right = std::fs::read_to_string(root.join("std/lock.dream")).unwrap();
    assert_eq!(right.matches(ONLY_THERE).count(), 2);
    let there = right.replace(ONLY_THERE, "if true");
    let mistaken = there.replace("if true { return false }", "if true { return true }");
    assert_ne!(there, mistaken);
    std::thread::scope(|s| {
        for (name, text, is_right) in [("right", there, true), ("mistaken", mistaken, false)] {
            let std = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("lock-on-macos-{name}"));
            let _ = std::fs::remove_dir_all(&std);
            copy_folder(&root.join("std"), &std);
            std::fs::write(std.join("lock.dream"), text).unwrap();
            s.spawn(move || {
                let o = Command::new(env!("CARGO_BIN_EXE_dream"))
                    .args(["test", "--orders=0", "--cache", env!("CARGO_TARGET_TMPDIR")])
                    .arg(std.join("lock.dream"))
                    .env("DREAM_ORDERS_AT_MOST", "400000")
                    .env("DREAM_STD", &std)
                    .env_remove("DREAM_DIAGNOSTICS")
                    .output()
                    .unwrap();
                let said = String::from_utf8_lossy(&[o.stdout, o.stderr].concat()).into_owned();
                assert_eq!(o.status.success(), is_right, "{name}\n{said}");
                assert!(if is_right { said.matches(": all ").count() == 5 } else { said.contains("all threads wait") }, "{name}\n{said}");
            });
        }
    });
}

#[test]
fn a_queue_that_others_steal_from_needs_each_of_its_fences() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let whole = std::fs::read_to_string(root.join("bench/expert/stealing.dream")).unwrap();
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("stealing");
    std::fs::create_dir_all(&dir).unwrap();
    let broken = [
        ("whole", "", ""),
        ("pop", "fence()\n        let top", "let top"),
        ("steal", "observe()\n        fence()", "observe()"),
        ("push", "publish(bottom + 1)\n        true", "put(bottom + 1)\n        true"),
        ("change", "self.bottom.publish(bottom)\n", "self.bottom.put(bottom)\n"),
    ];
    for (name, from, to) in broken {
        assert!(whole.contains(from));
        let file = dir.join(format!("{name}.dream"));
        std::fs::write(&file, whole.replacen(from, to, 1)).unwrap();
        let (said, passed) = orders(file.to_str().unwrap(), &["--orders"]);
        assert_eq!(passed, name == "whole", "{name}: {said}");
    }
}

#[test]
fn what_threads_of_dgrep_give_is_seen_in_turn_in_all_orders() {
    let turns = "apps/dgrep/turns.dream";
    let (said, passed) = orders_up_to(Some(1_500_000), turns, &["--orders=0"]);
    assert!(passed, "{said}");
    let text = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").join(turns)).unwrap();
    let early = r#"
test "what is given too early is not seen before its turn" {
    every_order(|| {
        let turns = Turns<usize>.new(2, 1, || 9)
        threads(|mut t| {
            t.start(|| turns.give(1, |mut held| held = 1))
            expect turns.look_at(0, false, |_| true) == None
            turns.close()
        })
    })
}
"#;
    let right = text[..text.find("\ntest ").unwrap()].to_owned() + early;
    let mistaken = right.replace("s.turn == turn && !s.is_full", "!s.is_full");
    assert_ne!(right, mistaken);
    for (name, text, is_right) in [("right", right, true), ("mistaken", mistaken, false)] {
        let file = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}_turns.dream"));
        std::fs::write(&file, text).unwrap();
        let (said, passed) = orders_up_to(Some(100_000), file.to_str().unwrap(), &["--orders=0"]);
        assert_eq!(passed, is_right, "{name}: {said}");
        assert!(is_right || said.contains("FAILED what is given too early is not seen before its turn"), "{said}");
    }
}
