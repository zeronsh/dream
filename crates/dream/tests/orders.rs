#![cfg(any(target_os = "linux", target_os = "freebsd"))]

use std::path::Path;
use std::process::Command;

fn orders(file: &str, more: &[&str]) -> (String, bool) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let o = Command::new(env!("CARGO_BIN_EXE_dream"))
        .args(["test", "--cache", env!("CARGO_TARGET_TMPDIR")])
        .args(more)
        .arg(file)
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
    assert!(passed && said.contains("8 passed, 0 failed"), "{said}");
    for wanted in [
        "two that add: all 2 orders",
        "four that add: all 24 orders",
        "one of both came first: all 3 orders",
        "what it stands for: all 2 orders",
        "under a lock: all ",
        "touch different things: all 2 orders",
        "read again and again: all 5 orders are right",
        "read by one step of a loop: all 3 orders that read an outdated value at most twice in a row are right",
    ] {
        assert!(said.contains(wanted), "{wanted}\n{said}");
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
    assert!(passed && said.contains("9 passed, 0 failed"), "{said}");
}

#[test]
fn what_std_does_without_locks_is_right_in_all_orders() {
    for (file, whole) in [
        ("lock", 5),
        ("crew", 1),
        ("cells", 1),
        ("mail", 2),
        ("thread", 4),
        ("walk", 1),
        ("task", 3),
        ("cores", 15),
    ] {
        let (said, passed) = orders(&format!("std/{file}.dream"), &["--orders=60"]);
        assert!(passed && said.contains(" 0 failed"), "{file}\n{said}");
        assert_eq!(said.matches(": all ").count(), whole, "{file}\n{said}");
    }
}

const MISTAKES: [(&str, &str, &str, &str); 17] = [
    (
        "sync",
        "if atomic_xchg(at, 0u32) == 2 {",
        "if atomic_xchg(at, 0u32) == 1 {",
        "all threads wait",
    ),
    (
        "sync",
        "if atomic_xchg(at, 0u32) == 2 { futex_wake(at, 1) }",
        "atomic_put(at, 0u32)\n    futex_wake(at, 1)",
        "nothing orders the two",
    ),
    (
        "lock",
        "atomic_store(addr_of(self.cradle.place().maker), 0usize)\n",
        "\n",
        "asked for by the code that makes it",
    ),
    (
        "lock",
        "atomic_put(addr_of(g.place().holder), 0usize)",
        "addr_of(g.place().holder).store(0)",
        "nothing orders the two",
    ),
    (
        "crew",
        "    atomic_store(addr_of(inbox_at(at).place().asleep), how)\n    if atomic_load(addr_of(inbox_at(at).place().first)) == 0 { return true }",
        "    if atomic_load(addr_of(inbox_at(at).place().first)) == 0 {\n        atomic_store(addr_of(inbox_at(at).place().asleep), how)\n        return true\n    }",
        "all threads wait",
    ),
    (
        "cells",
        "        let before = atomic_load(returned)\n        addr_of(cell_at(cell).place().next).store(before)\n        if atomic_cas(returned, before, cell).1 { break }\n    }\n    if atomic_add(addr_of(block.place().debt), -1isize) == 1 {",
        "        let before = atomic_load(returned)\n        addr_of(cell_at(cell).place().next).store(before)\n        if atomic_cas(returned, before, cell).1 { break }\n    }\n    if atomic_add(addr_of(block.place().debt), -1isize) < ALIVE / 2 {",
        "memory is used after it was given back",
    ),
    (
        "mail",
        "if !atomic_cas(state, OPEN, FILLING).1 {",
        "if atomic_load(state) != OPEN {",
        "",
    ),
    (
        "thread",
        "    if atomic_load(sleeping) > 0 { futex_wake(round, WOKEN_BY_ONE) }",
        "    if sleeping.load() > 0 { futex_wake(round, WOKEN_BY_ONE) }",
        "nothing orders the two",
    ),
    (
        "walk",
        "    unlock(q)\n    item\n}\n\nfn take_first",
        "    item\n}\n\nfn take_first",
        "all threads wait",
    ),
    (
        "cores",
        "    var at = atomic_xchg(addr_of(p.place().done), 0usize) & DONE_MASK\n",
        "    var at = atomic_load(addr_of(p.place().done)) & DONE_MASK\n    atomic_store(addr_of(p.place().done), 0usize)\n",
        "",
    ),
    (
        "cores",
        "    atomic_store(addr_of(w.place().top), top + 1)\n",
        "    atomic_publish(addr_of(w.place().top), top + 1)\n",
        "all threads wait",
    ),
    (
        "cores",
        "    if !atomic_cas(slot, o.address(), 0usize).1 { return false }\n",
        "    if atomic_load(slot) != o.address() { return false }\n    atomic_store(slot, 0usize)\n",
        "",
    ),
    (
        "cores",
        "if before >> COUNT_SHIFT == 1 { unpark(owner) }",
        "if before >> COUNT_SHIFT == 2 { unpark(owner) }",
        "all threads wait",
    ),
    (
        "cores",
        "while atomic_load(bell) == NAPS && !has_reason(w, f) { futex_wait(bell, NAPS) }",
        "while atomic_load(bell) == NAPS { futex_wait(bell, NAPS) }",
        "all threads wait",
    ),
    (
        "cores",
        "    if was_searching { atomic_sub",
        "    addr_of(w.place().is_searching).store(false)\n    if was_searching { atomic_sub",
        "nothing orders the two",
    ),
    (
        "cores",
        "    atomic_add(visitors, 1u32)\n    atomic_store(owner, 0usize)\n",
        "    atomic_store(owner, 0usize)\n    atomic_add(visitors, 1u32)\n",
        "memory is used after it was given back",
    ),
    (
        "cores",
        "(before +% ONE_EDGE) | marks",
        "before | marks",
        "",
    ),
];

#[test]
fn mistakes_in_what_std_does_without_locks_are_found() {
    let std = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../std");
    let copy = Path::new(env!("CARGO_TARGET_TMPDIR")).join("orders-std");
    let _ = std::fs::remove_dir_all(&copy);
    std::fs::create_dir_all(&copy).unwrap();
    let sources: Vec<_> = std::fs::read_dir(std)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_file())
        .collect();
    sources
        .iter()
        .for_each(|p| _ = std::fs::copy(p, copy.join(p.file_name().unwrap())).unwrap());
    let mut missed = String::new();
    for (file, right, wrong, wanted) in MISTAKES {
        let name = format!("{file}.dream");
        let place = copy.join(&name);
        let text = std::fs::read_to_string(&place).unwrap();
        assert!(text.contains(right), "{file}: {right}");
        std::fs::write(&place, text.replacen(right, wrong, 1)).unwrap();
        let o = Command::new(env!("CARGO_BIN_EXE_dream"))
            .args([
                "test",
                "--orders=30",
                "--cache",
                env!("CARGO_TARGET_TMPDIR"),
            ])
            .arg(copy.join(if file == "sync" { "thread.dream" } else { &name }))
            .env("DREAM_STD", &copy)
            .env_remove("DREAM_DIAGNOSTICS")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&o.stderr);
        if o.status.success()
            || !said.contains("an order of the steps fails")
            || !said.contains(wanted)
        {
            missed += &format!("{file}: {wrong}\n{said}\n");
        }
        std::fs::write(&place, text).unwrap();
    }
    assert!(missed.is_empty(), "{missed}");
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
