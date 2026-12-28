#[cfg(unix)]
#[path = "common/ended.rs"]
mod ended;

#[cfg(unix)]
use ended::{KILL, Started};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

const MOST_WORK: Duration = Duration::from_secs(10);
const LONGEST_REST: Duration = Duration::from_secs(10);
const LONGEST_WHERE_WORK_IS_NOT_SEEN: Duration = Duration::from_secs(60);
const LOOKS_EVERY: Duration = Duration::from_millis(100);
const TICKS_IN_A_SECOND: u64 = 100;

struct Mistake {
    name: &'static str,
    file: &'static str,
    tests: &'static str,
    seeds: u32,
    found: (&'static str, Option<u32>),
    changes: &'static [(&'static str, &'static str)],
}

const MISTAKES: &[Mistake] = &[
    Mistake {
        name: "kv: confirmed without a sync",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(0)),
        changes: &[("Fs.sync_data(self.log) catch", "Fs.size(self.log) catch")],
    },
    Mistake {
        name: "kv: the folder of a new log is not synced",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(0)),
        changes: &[("try Fs.sync_folder(folder)", "try Fs.create_dir(\"db/x\")\n    Fs.remove_dir(\"db/x\") else {}"), ("        Fs.sync_folder(folder)?\n", "")],
    },
    Mistake {
        name: "kv: the folder is not synced after a rename",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(1)),
        changes: &[(
            "Fs.replace(segment_path(self.folder, id), bytes)?",
            "let path = segment_path(self.folder, id)\n        let file = Fs.open(\"{path}.fresh\", Write)?\n        defer Fs.close(move file)\n        Fs.write_all(file, bytes)?\n        Fs.sync(file)?\n        Fs.rename(\"{path}.fresh\", path)?",
        )],
    },
    Mistake {
        name: "kv: a file is renamed before it is synced",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(1)),
        changes: &[(
            "Fs.replace(segment_path(self.folder, id), bytes)?",
            "let path = segment_path(self.folder, id)\n        Fs.save(\"{path}.fresh\", bytes)?\n        Fs.rename(\"{path}.fresh\", path)?\n        Fs.sync_folder(self.folder)?",
        )],
    },
    Mistake {
        name: "kv: a checksum that nobody looks at",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("every damaged byte is noticed", None),
        changes: &[("if crc32c(bytes[at + 4..end]) != get_u32(bytes, at) { fail BadChecksum { at } }", "")],
    },
    Mistake {
        name: "kv: a full log is left without a sync",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("what was synced survives when the program is stopped or the power fails", Some(0)),
        changes: &[("        self.sync()?\n        let id = take_id", "        let id = take_id")],
    },
    Mistake {
        name: "kv: a compaction that ends halfway counts",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(57)),
        changes: &[("let first = first_segment(folder, ids)?", "let first = 0u32")],
    },
    Mistake {
        name: "kv: old segments are removed on the word of a rename that is not synced",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 200_000,
        found: ("what was synced survives when the program is stopped or the power fails", Some(14511)),
        changes: &[("        Fs.sync_folder(folder)?\n", "")],
    },
    Mistake {
        name: "kv: work goes on after a sync that failed",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(2)),
        changes: &[("e => { self.broken = Some(e); fail Io(e) }", "e => fail Io(e)")],
    },
    Mistake {
        name: "kv: closing is silent about a sync that failed",
        file: "examples/kv/store.dream",
        tests: "examples/kv/store.dream",
        seeds: 1000,
        found: ("nothing is confirmed after a sync that failed", Some(7)),
        changes: &[("        kept?\n", "        kept else {}\n")],
    },
    Mistake {
        name: "quorum: a node answers without a sync",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(0)),
        changes: &[("Fs.write_synced(self.journal, [self.unsaved.bytes()])?", "Fs.write_all(self.journal, self.unsaved.bytes())?")],
    },
    Mistake {
        name: "quorum: half of the nodes are enough",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(54)),
        changes: &[("self.nodes.len / 2 + 1", "self.nodes.len / 2")],
    },
    Mistake {
        name: "quorum: a node votes twice in one term",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(0)),
        changes: &[("let is_free = self.vote is None || self.vote == Some(who)", "let is_free = true")],
    },
    Mistake {
        name: "quorum: a vote is not written down",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 20_000,
        found: ("what was accepted stays, once and in one order on every node", Some(105)),
        changes: &[("if self.vote is None { self.promise(term, Some(who)) }", "self.vote = Some(who)")],
    },
    Mistake {
        name: "quorum: a node with a shorter log is elected",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(0)),
        changes: &[("|| !is_newer ", "")],
    },
    Mistake {
        name: "quorum: entries are appended after others than those of the leader",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(1)),
        changes: &[("|| after > 0 && self.log[after - 1].term != after_term", "")],
    },
    Mistake {
        name: "quorum: a message that comes late cuts the log",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(2)),
        changes: &[("if at >= self.log.len || self.log[at].term != entry.term {", "if true {")],
    },
    Mistake {
        name: "quorum: a question asked again is a new entry",
        file: "examples/quorum/main.dream",
        tests: "examples/quorum/main.dream",
        seeds: 1000,
        found: ("what was accepted stays, once and in one order on every node", Some(0)),
        changes: &[("if self.log.iter().any(|e| e.number == number) { return }", "")],
    },
    Mistake {
        name: "actor: confirmed without a sync",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("a full disk loses nothing that was answered", Some(0)),
        changes: &[("    aside(b, || Fs.write_synced(file, parts, Some(position))?)?", "    var at = position\n    for part in parts {\n        write_at(b, fd, at, part)?\n        at += part.len as u64\n    }")],
    },
    Mistake {
        name: "actor: what a failed sync left on the disk comes back",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream comes",
        seeds: 20_000,
        found: ("what was not there after a start never comes back", Some(588)),
        changes: &[("    addr_of(b.place().is_in_doubt).store(true)\n", "")],
    },
    Mistake {
        name: "actor: what a start did not find comes back",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream comes",
        seeds: 50_000,
        found: ("what was not there after a start never comes back", Some(1411)),
        changes: &[("blank[..min(memory.len -| (PAGE + upto), HEAD)]", "blank[..0]")],
    },
    Mistake {
        name: "actor: a lost part of the log is used again with what is in it",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream comes",
        seeds: 400_000,
        found: ("what was not there after a start never comes back", Some(67380)),
        changes: &[("    blank_out(b, segment.fd, PAGE as u64, got)?\n", "")],
    },
    Mistake {
        name: "actor: what a reused file said about the part after it is believed",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("what an actor answered survives every power failure", Some(80)),
        changes: &[("    if page.read<u64>(NOTE + 16) != into.turn { return }\n", "")],
    },
    Mistake {
        name: "actor: nothing says that a part of the log goes on in another",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream missing",
        seeds: 200,
        found: ("a part of the log that is missing is an error at the start", Some(6)),
        changes: &[("    note_in_the_part_before(b, folder)?\n", "")],
    },
    Mistake {
        name: "actor: a part of the log changes its version",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors_change.dream older",
        seeds: 200_000,
        found: ("a program reads what an older one wrote", Some(56024)),
        changes: &[("last.peek().start != place || last.peek().version != b.peek().version", "last.peek().start != place"), ("    write_title(b, bytes)?\n    note_in_the_part_before(b, folder)?", "    addr_of(segment_at(b, b.peek().count - 1).place().version).store(b.peek().version)\n    write_title(b, bytes)?\n    note_in_the_part_before(b, folder)?")],
    },
    Mistake {
        name: "actor: a timer rings although nothing says that it was set",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream full",
        seeds: 200_000,
        found: ("a full disk loses nothing that was answered", Some(6363)),
        changes: &[("        addr_of(card_at(c).place().alarm).store(0)\n", "")],
    },
    Mistake {
        name: "actor: the folder is not synced when a part of the log begins",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("a full disk loses nothing that was answered", Some(8)),
        changes: &[("        sync_folder(b, folder) catch {\n            e => {\n                close(b, segment.fd)\n                fail e\n            }\n        }\n", "")],
    },
    Mistake {
        name: "actor: the folder does not know of a part that was prepared",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("failing writes and syncs lose nothing that was answered", Some(1)),
        changes: &[("        at += part\n    }\n    sync_folder(b, folder)?\n", "        at += part\n    }\n")],
    },
    Mistake {
        name: "actor: the end of a log is believed without its checksum",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("damage in the middle of a log is an error at the start", None),
        changes: &[("whole(head.len as usize) <= len && head.sum == sum_of(b.peek().secret, place, at)", "whole(head.len as usize) <= len")],
    },
    Mistake {
        name: "actor: after a failed write the next goes on in the same part",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("a full disk loses nothing that was answered", Some(5)),
        changes: &[("    addr_of(b.place().begins).store(true)\n    addr_of(b.place().is_in", "    addr_of(b.place().is_in")],
    },
    Mistake {
        name: "actor: askers of a failed write hear that all is well",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("a full disk loses nothing that was answered", Some(0)),
        changes: &[("        call_every(line.peek(), Some(error))\n", "        call_every(line.peek(), None)\n")],
    },
    Mistake {
        name: "actor: what a failed write held stays in memory",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("what was not there after a start never comes back", Some(26)),
        changes: &[("    each_unsettled(b, undo, error)\n", "")],
    },
    Mistake {
        name: "actor: only the batch that was written is undone, not the next",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("failing writes and syncs lose nothing that was answered", Some(0)),
        changes: &[("for batch in [b.peek().leaving, b.peek().collecting] {", "for batch in [b.peek().leaving] {")],
    },
    Mistake {
        name: "actor: the log goes on behind a hole after a failed write",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("what was not there after a start never comes back", Some(7)),
        changes: &[("    addr_of(b.place().end).store(b.peek().settled)\n", "")],
    },
    Mistake {
        name: "actor: what a stopped program wrote is read but not synced",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 100000,
        found: ("what was not there after a start never comes back", Some(28)),
        changes: &[("    write_and_sync(b, s.fd, 0, [page])?\n", ""), ("(PAGE + from) as u64, [\n        batch,", "(PAGE + upto) as u64, [")],
    },
    Mistake {
        name: "actor: parts of the log are removed before the pictures that replace them are on the disk",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("failing writes and syncs lose nothing that was answered", Some(2)),
        changes: &[("    wait_until_settled(book, book.peek().end)?\n    drop_segments(", "    drop_segments("), ("        wait_until_settled(book, book.peek().end)?\n        while shard_at(s).peek().first != 0 && has(", "        while shard_at(s).peek().first != 0 && has(")],
    },
    Mistake {
        name: "actor: parts of the log are given away while the last title still names them",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("failing writes and syncs lose nothing that was answered", Some(3)),
        changes: &[("    wait_for_title(b)?\n", "")],
    },
    Mistake {
        name: "actor: answered before the events are on the disk",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("        if ended is Ok(upto) && shard_at(s).peek().options.waits_for_disk {\n", "        if ended is Ok(upto) && upto == u64.MAX {\n")],
    },
    Mistake {
        name: "actor: a reader sees what may still be lost",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("a full disk loses nothing that was answered", Some(0)),
        changes: &[("    if card_at(c).peek().end == 0 { 0 } else { card_at(c).peek().end + 1 }", "    if card_at(c).peek().end == 0 || !wrote { 0 } else { card_at(c).peek().end + 1 }"), ("    if hold_of(c).peek().applied > 0 { finish_events", "    let wrote = hold_of(c).peek().applied > 0\n    if hold_of(c).peek().applied > 0 { finish_events")],
    },
    Mistake {
        name: "actor: an actor sleeps before its events are on the disk",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("what was not there after a start never comes back", Some(115)),
        changes: &[("    if card_at(c).peek().end != 0 && book_of(s).peek().settled <= card_at(c).peek().end {\n        return false\n    }\n", "")],
    },
    Mistake {
        name: "actor: an actor sleeps while somebody asks it",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("    if card_at(c).peek().hold != 0 || has(c, RECHECK) { return false }", "    if is_asked(c) || has(c, RECHECK) { return false }")],
    },
    Mistake {
        name: "actor: a message that failed leaves its first events",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("    if !is_right || is_too_large {", "    if is_too_large {")],
    },
    Mistake {
        name: "actor: a turn on a state that was undone is written",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("a full disk loses nothing that was answered", Some(0)),
        changes: &[("    if has(c, STALE) {\n        give_back_pending(s, c)", "    if false {\n        give_back_pending(s, c)")],
    },
    Mistake {
        name: "actor: an undone state is handed on",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("a full disk loses nothing that was answered", Some(0)),
        changes: &[("    if has(c, STALE) { throw_away(s, c) }\n", "")],
    },
    Mistake {
        name: "actor: an actor that was never written is rung",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("what was not there after a start never comes back", Some(63)),
        changes: &[("    if !is_known(s, hash) { return }\n    let card = take_turn<A>(s, hash, None, false)?\n    let alarm", "    let card = take_turn<A>(s, hash, None, false)?\n    let alarm")],
    },
    Mistake {
        name: "actor: the folder of the actors is not synced",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what was not there after a start never comes back", Some(2)),
        changes: &[("    Fs.sync_folder(above)?\n", "")],
    },
    Mistake {
        name: "actor: a cancelled asker stays in line",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("    if !a.peek().called {\n        step_out(s, c, a)", "    if !a.peek().called {")],
    },
    Mistake {
        name: "actor: who holds an actor is forgotten while somebody asks it",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_on_simulated_cores.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure of simulated cores", Some(0)),
        changes: &[("    if hold_at(at).peek().first != 0 { return }\n", "")],
    },
    Mistake {
        name: "actor: an asker that was given the actor takes it once more",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_on_simulated_cores.dream",
        seeds: 1000,
        found: ("what an actor answered survives every power failure of simulated cores", Some(113)),
        changes: &[("        if a.peek().is_free && !a.peek().called {", "        if a.peek().is_free {")],
    },
    Mistake {
        name: "actor: a cancelled asker keeps the actor",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("a full disk loses nothing that was answered", Some(65)),
        changes: &[("{ send_back_more(s, hash) } else { hand_on(s, c) }", "{ send_back_more(s, hash) } else {}")],
    },
    Mistake {
        name: "actor: a clerk answers before the events are on the disk",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_on_simulated_cores.dream",
        seeds: 5000,
        found: ("what an actor answered survives every power failure of simulated cores", Some(0)),
        changes: &[("if !waits && !is_ahead || is_settled(book, upto) { return", "if !waits && !is_ahead || is_settled(book, upto) || upto > 0 { return")],
    },
    Mistake {
        name: "actor: a clerk says that a turn is done which nobody carried out",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_on_simulated_cores.dream",
        seeds: 5000,
        found: ("what an actor answered survives every power failure of simulated cores", Some(0)),
        changes: &[("    if c == 0 { return answer(at, SENT_BACK, None) }", "    if c == 0 { return answer(at, DONE, None) }")],
    },
    Mistake {
        name: "actor: a full line takes one more who would not wait",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("what was not there after a start never comes back", Some(0)),
        changes: &[("if refuses && hold_of(c)", "if !refuses && hold_of(c)")],
    },
    Mistake {
        name: "actor: actors wait for each other for ever",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("actors that wait for each other are told so", Some(0)),
        changes: &[("{ break_deadlocks(s) }", "{}")],
    },
    Mistake {
        name: "actor: alarms are forgotten when the program starts again",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("    if alarm != 0 { alarms.insert(head.hash, alarm) } else", "    if alarm != 0 {} else")],
    },
    Mistake {
        name: "actor: an alarm that is set rings only after a restart",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("an alarm rings while the program runs, also when the actor sleeps", Some(0)),
        changes: &[("    if alarm != 0 { ring_at(s, alarm, card_at(c).peek().hash) }\n}\n", "}\n")],
    },
    Mistake {
        name: "actor: old events are read as new ones",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_change.dream",
        seeds: 1000,
        found: ("a program reads what an older one wrote", Some(0)),
        changes: &[("A.event_of(old.version, mut from)?", "A.event_of(A.version(), mut from)?")],
    },
    Mistake {
        name: "actor: a missing step is noticed only when an actor wakes",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_change.dream",
        seeds: 1000,
        found: ("a missing step is an error at the start and loses nothing", None),
        changes: &[("            if still_reads(new, old) { continue }\n            fail Unfit", "            if still_reads(new, old) || true { continue }\n            fail Unfit")],
    },
    Mistake {
        name: "actor: an old picture is read as a new one",
        file: "packages/actor/src/actor.dream",
        tests: "tests/packages/actors_change.dream",
        seeds: 1000,
        found: ("a program reads what an older one wrote", Some(0)),
        changes: &[("A.state_of(old.version, mut rest)?", "A.state_of(A.version(), mut rest)?")],
    },
    Mistake {
        name: "actor: a hole in the middle of a log is taken for its end",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 1000,
        found: ("damage in the middle of a log is an error at the start", None),
        changes: &[("            if is_last && !later_batch(b, place, at + offset, len - offset) { break }", "            if is_last { break }")],
    },
    Mistake {
        name: "actor: the newest title is not the one that counts",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("what an actor answered survives every power failure", Some(0)),
        changes: &[("others.sort_by(|a, b| a.turn.cmp(b.turn))", "others.sort_by(|a, b| b.turn.cmp(a.turn))")],
    },
    Mistake {
        name: "actor: a part that is missing in the middle is passed over",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 5000,
        found: ("a part of the log that is missing is an error at the start", Some(0)),
        changes: &[("            fail Damaged { part: before.name, at: 0 }\n        }\n        before", "            break\n        }\n        before")],
    },
    Mistake {
        name: "actor: a record that was meant for another place is believed",
        file: "packages/actor/src/actor/logbook.dream",
        tests: "tests/packages/actors.dream",
        seeds: 20000,
        found: ("what an actor answered survives every power failure", Some(2)),
        changes: &[("(secret ^ place *% 0x9e37_79b9_7f4a_7c15) >> 32", "(secret ^ (place & 0)) >> 32")],
    },
    Mistake {
        name: "embers: a base older than the log of a cell",
        file: "examples/embers/host.dream",
        tests: "examples/embers/host.dream",
        seeds: 1000,
        found: ("who was away for long gets a cell whole when its log is too short", None),
        changes: &[("|| c.known_from > known_tick", "")],
    },
    Mistake {
        name: "embers: a player who went out of sight is not told",
        file: "examples/embers/host.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(11)),
        changes: &[("if was_seen { news.gone.push(i as u8) }", "")],
    },
    Mistake {
        name: "embers: a shot that ended is not told",
        file: "examples/embers/host.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(0)),
        changes: &[("if was_seen { news.over.push(slot as u16) }", "")],
    },
    Mistake {
        name: "embers: the log of a cell is read one tick too short",
        file: "examples/embers/host.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(0)),
        changes: &[("c.log[k - 1].0 > known_tick", "c.log[k - 1].0 > known_tick + 1")],
    },
    Mistake {
        name: "embers: a guest who starts again keeps its old base",
        file: "examples/embers/host.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(225)),
        changes: &[("self.seats[seat].acked = None", "")],
    },
    Mistake {
        name: "embers: another shot in the slot of an old one",
        file: "examples/embers/host.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(3)),
        changes: &[("(!was_seen || shot.born > known_tick)", "(!was_seen)")],
    },
    Mistake {
        name: "embers: a difference is applied to the newest state",
        file: "examples/embers/guest.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(4)),
        changes: &[("let at = self.states.iter().position(|s| s.tick == base) else { return false }", "let at = self.states.len - 1")],
    },
    Mistake {
        name: "embers: a state that comes late replaces a newer one",
        file: "examples/embers/guest.dream",
        tests: "examples/embers/games.dream",
        seeds: 1000,
        found: ("every player ends in the state of the server, whatever the network does", Some(0)),
        changes: &[("if self.now() is Some(known) && known.tick >= news.tick { return false }", "")],
    },
];

fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..").canonicalize().unwrap()
}

fn package_of(mistake: &Mistake) -> Option<&str> {
    mistake.file.strip_prefix("packages/")?.split('/').next()
}

fn copy_with(mistake: &Mistake, to: &Path) {
    let file = repository().join(mistake.file);
    let from = match package_of(mistake) {
        Some(name) => repository().join("packages").join(name),
        None => file.parent().unwrap().to_owned(),
    };
    let to = &package_of(mistake).map_or(to.to_owned(), |name| to.join(name));
    let mut sources: HashMap<PathBuf, String> = HashMap::new();
    let mut pending = vec![from.clone()];
    while let Some(folder) = pending.pop() {
        for path in std::fs::read_dir(&folder).unwrap().map(|e| e.unwrap().path()) {
            if path.is_dir() && package_of(mistake).is_some() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "dream" || e == "assume" || e == "toml") {
                sources.insert(to.join(path.strip_prefix(&from).unwrap()), std::fs::read_to_string(&path).unwrap());
            }
        }
    }
    for (old, new) in mistake.changes {
        let found: usize = sources.values().map(|text| text.matches(old).count()).sum();
        assert_eq!(found, 1, "{}: `{old}` is there {found} times", mistake.name);
        for text in sources.values_mut() {
            *text = text.replace(old, new);
        }
    }
    for (path, text) in &sources {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
}

fn seeds_until_found(mistake: &Mistake, folder: &Path) -> Result<u32, String> {
    copy_with(mistake, folder);
    if let Some(seed) = found_as_before(mistake, folder) {
        return Ok(seed);
    }
    let few = 200.min(mistake.seeds);
    try_seeds(mistake, folder, few).or_else(|_| try_seeds(mistake, folder, mistake.seeds))
}

fn test(mistake: &Mistake, folder: Option<&Path>, to: &Path, how: &[&str], only: Option<&str>) -> Output {
    let mut test = Command::new(env!("CARGO_BIN_EXE_dream"));
    let file = Path::new(mistake.tests.split(' ').next().unwrap());
    let tests = match folder {
        Some(folder) if mistake.file.starts_with("std/") => {
            test.env("DREAM_STD", folder);
            repository().join(file)
        }
        Some(folder) if package_of(mistake).is_some() => {
            test.env("DREAM_PACKAGES", folder);
            repository().join(file)
        }
        Some(folder) => folder.join(file.file_name().unwrap()),
        None => repository().join(file),
    };
    test.arg("test").args(how).args([tests.to_str().unwrap(), "-o", to.to_str().unwrap()]).args(only).output().unwrap()
}

fn said(ran: Output) -> String {
    String::from_utf8_lossy(&[ran.stdout, ran.stderr].concat()).into_owned()
}

fn build(mistake: &Mistake, folder: Option<&Path>, to: &Path) {
    let built = test(mistake, folder, to, &["--no-run"], None);
    assert!(built.status.success(), "{}: {}", mistake.name, said(built));
}

struct Watched {
    process: u32,
    started: Instant,
    looked: Instant,
    ticks: u64,
    rested: Duration,
}

impl Watched {
    fn new(process: u32) -> Watched {
        let now = Instant::now();
        Watched { process, started: now, looked: now, ticks: 0, rested: Duration::ZERO }
    }

    fn work(&self) -> Option<(u64, bool)> {
        let threads = std::fs::read_dir(format!("/proc/{}/task", self.process)).ok()?;
        let told = threads.flatten().filter_map(|t| std::fs::read_to_string(t.path().join("stat")).ok());
        let is_awake = told.map(|t| t.rsplit_once(") ").is_some_and(|(_, rest)| !rest.starts_with('S'))).fold(false, |a, b| a | b);
        let all = std::fs::read_to_string(format!("/proc/{}/stat", self.process)).ok()?;
        let fields: Vec<&str> = all.rsplit_once(") ")?.1.split(' ').collect();
        Some((fields.get(11)?.parse::<u64>().ok()? + fields.get(12)?.parse::<u64>().ok()?, is_awake))
    }

    fn does_not_end(&mut self) -> Option<String> {
        let passed = self.looked.elapsed();
        if passed < LOOKS_EVERY {
            return None;
        }
        self.looked = Instant::now();
        let Some((ticks, is_awake)) = self.work() else {
            return (self.started.elapsed() > LONGEST_WHERE_WORK_IS_NOT_SEEN).then(|| format!("it did not end within {LONGEST_WHERE_WORK_IS_NOT_SEEN:?}"));
        };
        self.rested = if is_awake || ticks != self.ticks { Duration::ZERO } else { self.rested + passed.min(2 * LOOKS_EVERY) };
        self.ticks = ticks;
        if ticks > MOST_WORK.as_secs() * TICKS_IN_A_SECOND {
            return Some(format!("it did not end after {MOST_WORK:?} of work"));
        }
        (self.rested > LONGEST_REST).then(|| format!("all of it slept for {LONGEST_REST:?}"))
    }
}

fn failure(program: &Path, (name, seed): (&str, Option<u32>)) -> Option<String> {
    let mut run = Command::new(program);
    run.arg(name).envs(seed.map(|seed| ("DREAM_SEED", seed.to_string()))).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::piped());
    #[cfg(unix)]
    std::os::unix::process::CommandExt::process_group(&mut run, 0);
    let mut run = run.spawn().unwrap();
    let mut errors = run.stderr.take().unwrap();
    let reader = std::thread::spawn(move || {
        let mut all = vec![];
        errors.read_to_end(&mut all).map(|_| String::from_utf8_lossy(&all).into_owned()).unwrap()
    });
    let mut watched = Watched::new(run.id());
    while run.try_wait().unwrap().is_none() {
        if let Some(why) = watched.does_not_end() {
            #[cfg(unix)]
            assert!(Started::group_of(&run).tell(KILL), "{name} is not stopped");
            #[cfg(not(unix))]
            run.kill().unwrap();
            run.wait().unwrap();
            return Some(why);
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    let said = reader.join().unwrap();
    let fails = said.lines().any(|l| l.strip_prefix("FAILED ") == Some(name));
    fails.then(|| format!("after {:?}, {}:\n{said}", watched.started.elapsed(), run.wait().unwrap()))
}

fn found_as_before(mistake: &Mistake, folder: &Path) -> Option<u32> {
    let seed = mistake.found.1;
    assert!(seed.is_none_or(|seed| seed < mistake.seeds), "{}", mistake.name);
    let program = folder.join("tests");
    build(mistake, Some(folder), &program);
    failure(&program, mistake.found).map(|_| seed.map_or(1, |seed| seed + 1))
}

fn only_the_mistakes_fail(mistakes: &[&Mistake], folder: &Path) {
    std::fs::create_dir_all(folder).unwrap();
    let mut runs: BTreeMap<&str, (&Mistake, BTreeSet<(&str, Option<u32>)>)> = BTreeMap::new();
    for mistake in mistakes {
        runs.entry(mistake.tests.split(' ').next().unwrap()).or_insert((mistake, BTreeSet::new())).1.insert(mistake.found);
    }
    std::thread::scope(|threads| {
        for (i, (file, (mistake, found))) in runs.into_iter().enumerate() {
            threads.spawn(move || {
                let program = folder.join(i.to_string());
                build(mistake, None, &program);
                found.into_iter().for_each(|run| if let Some(why) = failure(&program, run) { panic!("{file}: {run:?} fails without a mistake, {why}") });
            });
        }
    });
}

fn try_seeds(mistake: &Mistake, folder: &Path, count: u32) -> Result<u32, String> {
    let said = said(test(mistake, Some(folder), &folder.join("tests"), &["--seeds", &count.to_string()], mistake.tests.split_once(' ').map(|t| t.1)));
    let seeds = said.lines().filter_map(|l| l.strip_prefix("seed ")?.split_once(" of ")?.0.parse::<u32>().ok());
    let without_seed = said.lines().any(|l| l.starts_with("FAILED")).then_some(0);
    seeds.min().or(without_seed).map(|seed| seed + 1).ok_or_else(|| format!("{}: not found in {count} seeds\n{said}", mistake.name))
}

fn find_all(folder: &str) {
    let mistakes: Vec<&Mistake> = MISTAKES.iter().filter(|m| m.file.starts_with(folder)).collect();
    let scratch = std::env::temp_dir().join(format!("dream-mistakes-{folder}-{}", std::process::id()));
    let (next, results) = (AtomicUsize::new(0), Mutex::new(vec![None; mistakes.len()]));
    std::thread::scope(|threads| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |n| n.get()) {
            threads.spawn(|| {
                while let Some((i, mistake)) = Some(next.fetch_add(1, Ordering::Relaxed)).and_then(|i| Some((i, *mistakes.get(i)?))) {
                    let folder = scratch.join(i.to_string());
                    let found = seeds_until_found(mistake, &folder);
                    _ = std::fs::remove_dir_all(&folder);
                    results.lock().unwrap()[i] = Some(found);
                }
            });
        }
    });
    only_the_mistakes_fail(&mistakes, &scratch);
    std::fs::remove_dir_all(&scratch).unwrap();
    let (mut table, mut missed) = (String::new(), String::new());
    for (mistake, result) in mistakes.iter().zip(results.into_inner().unwrap()) {
        match result.expect("a mistake was not tried") {
            Ok(seeds) => writeln!(table, "{seeds:7}  {}", mistake.name).unwrap(),
            Err(why) => writeln!(missed, "{why}").unwrap(),
        }
    }
    println!("runs until each mistake is found:\n{table}");
    assert!(missed.is_empty(), "{missed}");
}

#[test]
fn a_made_up_world_finds_every_mistake_of_the_examples() {
    find_all("examples");
}

#[test]
fn a_made_up_world_finds_every_mistake_of_the_packages() {
    find_all("packages");
}
