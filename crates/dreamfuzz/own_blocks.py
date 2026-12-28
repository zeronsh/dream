import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = pathlib.Path(os.environ.get("DREAM_ROOT") or pathlib.Path(__file__).resolve().parents[2])
WORD = 167
BOOK = """
const OWN_BOOK_WORD: usize = %d
const OWN_IDS: usize = 1048576
const OWN_PLACES: usize = 4194304
const OWN_FIRST: usize = 16 + OWN_IDS
const OWN_BYTES: usize = (OWN_FIRST + OWN_PLACES * 4) * 8
const OWN_FULL: usize = 3500000
const OWN_TOLD: str = "%s"

@noinline
fn own_book() -> ptr<usize> {
    let word = first_block().add(OWN_BOOK_WORD)
    if atomic_load(word) == 0 {
        let new = sys.map_reserved(OWN_BYTES)
        if sys.failed(new) { panic("own blocks: no room for the book of blocks") }
        if !atomic_cas(word, 0usize, new as usize).1 { sys.unmap(new as usize, OWN_BYTES) }
    }
    int_to_ptr<usize>(atomic_load(word))
}

fn own_enter() -> ptr<usize> {
    let book = own_book()
    while atomic_xchg(book, 1usize) != 0 {}
    book
}

fn own_leave(book: ptr<usize>) { atomic_store(book, 0usize) }

fn own_place(book: ptr<usize>, key: usize) -> ptr<usize> {
    var i = ((key as u64 *%% 0x9e37_79b9_7f4a_7c15) >> 42) as usize
    loop {
        let place = book.add(OWN_FIRST + i %% OWN_PLACES * 4)
        let known = place.load()
        if known == key || known == 0 { return place }
        i += 1
    }
}

fn own_lives(book: ptr<usize>, id: usize) -> bool { book.add(16 + id %% OWN_IDS).load() == id }

fn own_begin(book: ptr<usize>) -> usize {
    let id = book.add(1).load() + 1
    book.add(1).store(id)
    book.add(16 + id %% OWN_IDS).store(id)
    id
}

@noinline
fn own_new() -> usize {
    let book = own_enter()
    let id = own_begin(book)
    own_leave(book)
    id
}

@noinline
fn own_end(id: usize) {
    if id == 0 { return }
    let book = own_enter()
    if own_lives(book, id) { book.add(16 + id %% OWN_IDS).store(0) }
    own_leave(book)
}

@noinline
fn own_shared(table: usize) -> usize {
    let book = own_enter()
    let place = own_place(book, table)
    if place.load() == 0 || place.add(3).load() != 2 || !own_lives(book, place.add(1).load()) {
        place.store(table)
        place.add(1).store(own_begin(book))
        place.add(3).store(2)
    }
    let id = place.add(1).load()
    own_leave(book)
    id
}

@cold
@noinline
fn own_tell(what: str, why: str, p: usize, size: usize, had: usize) {
    var room = [0u8; 700]
    let at = addr_of_mut(mut room).address()
    let n = sys.linux(89, slice_ptr(str_bytes("/proc/self/exe\\0")).address(), at, 600, 0, 0, 0)
    let told = sys.linux(257, 0 -%% 100, slice_ptr(str_bytes(OWN_TOLD)).address(), 0x441, 0x1b6, 0, 0)
    if told >= 0 {
        for t in [what, why, " in "] {
            sys.linux(1, told as usize, slice_ptr(str_bytes(t)).address(), t.len, 0, 0, 0)
        }
        if n > 0 { sys.linux(1, told as usize, at, n as usize, 0, 0, 0) }
        sys.linux(1, told as usize, slice_ptr(str_bytes("\\n")).address(), 1, 0, 0, 0)
        sys.linux(3, told as usize, 0, 0, 0, 0, 0)
    }
    panic("own blocks: {what}{why}: {size} bytes at {p}, known with {had}")
}

@noinline
fn own_take(id: usize, p: usize, size: usize) {
    if size == 0 { return }
    let book = own_enter()
    if book.add(2).load() < OWN_FULL {
        let place = own_place(book, p)
        let is_held = place.load() == p && place.add(3).load() == 1 && own_lives(book, place.add(1).load())
        let had = place.add(2).load()
        if place.load() == 0 { book.add(2).store(book.add(2).load() + 1) }
        place.store(p)
        place.add(1).store(id)
        place.add(2).store(size)
        place.add(3).store(1)
        own_leave(book)
        if is_held { own_tell("allocating ", "a block that somebody still has", p, size, had) }
        return
    }
    own_leave(book)
}

@noinline
fn own_give(id: usize, p: usize, size: usize, what: str) {
    if size == 0 { return }
    let book = own_enter()
    if book.add(2).load() >= OWN_FULL { return own_leave(book) }
    let place = own_place(book, p)
    let (known, owner, had, state) = (place.load(), place.add(1).load(), place.add(2).load(), place.add(3).load())
    let is_alive = own_lives(book, owner)
    if known == p && owner == id && state == 1 { place.add(3).store(0) }
    own_leave(book)
    if known != p || state == 2 { return own_tell(what, "a block that no heap made", p, size, 0) }
    if owner != id && !is_alive { return own_tell(what, "a block of a heap that has ended, or of none", p, size, had) }
    if owner != id { return own_tell(what, "a block of another heap", p, size, had) }
    if state != 1 { return own_tell(what, "a block that was given back already", p, size, had) }
    let is_watched = watch_table().address() != 0 && had == size + 16
    if had != size && !is_watched { own_tell(what, "a block with another size than it has", p, size, had) }
}

@noinline
fn own_adopt(id: usize, p: usize) {
    let book = own_enter()
    let place = own_place(book, p)
    if place.load() == p && place.add(3).load() == 1 && own_lives(book, place.add(1).load()) { place.add(1).store(id) }
    own_leave(book)
}

@noinline
fn own_not_of_a_heap(p: usize, size: usize, what: str) {
    if size == 0 || atomic_load(first_block().add(OWN_BOOK_WORD)) == 0 { return }
    let book = own_enter()
    let place = own_place(book, p)
    let is_held = place.load() == p && place.add(3).load() == 1 && own_lives(book, place.add(1).load())
    let had = place.add(2).load()
    own_leave(book)
    if is_held { own_tell(what, "a block that a heap made, in an arena", p, size, had) }
}

"""
HEAP = """impl Alloc for Heap {
    @lang("Heap.alloc")
    fn alloc(mut self, size: usize, align: usize) -> ptr<u8> {
        let p = self.own_alloc(size, align)
        own_take(self.own_id(), p.address(), size)
        p
    }
    @lang("Heap.grow")
    fn grow(mut self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        own_give(self.own_id(), p.address(), old, "growing ")
        let q = self.own_grow(p, old, new, align)
        own_take(self.own_id(), q.address(), new)
        q
    }
    @lang("Heap.free")
    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {
        own_give(self.own_id(), p.address(), size, "freeing ")
        self.own_free(p, size, align)
    }
"""
SHARED = """impl Alloc for SharedArena {
    fn alloc(self, size: usize, align: usize) -> ptr<u8> {
        let p = self.own_alloc(size, align)
        own_take(own_shared(self.table.address()), p.address(), size)
        p
    }
    fn grow(self, p: ptr<u8>, old: usize, new: usize, align: usize) -> ptr<u8> {
        own_give(own_shared(self.table.address()), p.address(), old, "growing (shared) ")
        let q = self.own_grow(p, old, new, align)
        own_take(own_shared(self.table.address()), q.address(), new)
        q
    }
    fn free(self, p: ptr<u8>, size: usize, align: usize) {
        own_give(own_shared(self.table.address()), p.address(), size, "freeing (shared) ")
        self.own_free(p, size, align)
    }
"""


def once(text, before, after, what):
    if text.count(before) != 1:
        sys.exit(f"std/alloc.dream has no {what} of the kind this program changes")
    return text.replace(before, after)


def checked(text, name, wrappers, more):
    head = f"impl Alloc for {name} {{\n"
    start = text.index(head)
    end = re.compile(r"\n    (?:@lang\(\"[A-Za-z_.]+\"\)\n    (?:@noinline\n    )?)?fn alloc_zeroed\(").search(text, start).start() + 1
    plain = text[start + len(head):end]
    plain = re.sub(r"    @lang\([^\n]*\n", "", plain)
    for method in ["alloc", "grow", "free"]:
        plain, n = re.subn(rf"\n?    fn {method}\(", lambda m: m[0].replace(f"fn {method}(", f"fn own_{method}("), plain)
        if n != 1:
            sys.exit(f"std/alloc.dream has no `{name}.{method}` of the kind this program changes")
    return text[:start] + f"impl {name} {{\n{plain}{more}}}\n\n" + wrappers + text[end:]


def std_with_a_book(std, told):
    path = std / "alloc.dream"
    text = path.read_text()
    used = {int(n) for f in std.glob("*.dream") for n in re.findall(r"_WORD: usize = (\d+)\n", f.read_text())}
    if WORD in used:
        sys.exit(f"word {WORD} of the block of a thread is no longer free")
    text = once(text, "    left_until_gathered: usize = 524288\n", "    left_until_gathered: usize = 524288\n    own: usize = 0\n", "`Heap`")
    text = checked(text, "Heap", HEAP, "    fn own_id(mut self) -> usize {\n        if self.own == 0 { self.own = own_new() }\n        self.own\n    }\n")
    text = checked(text, "SharedArena", SHARED, "")
    text = once(text, "    fn release(mut self) {\n        while self.large.at != 0 {", "    fn release(mut self) {\n        own_end(self.own)\n        self.own = 0\n        while self.large.at != 0 {", "`Heap.release`")
    text = once(text, "        if self.table.address() == 0 { return }\n        strike_off(self.table)\n", "        if self.table.address() == 0 { return }\n        own_end(own_shared(self.table.address()))\n        strike_off(self.table)\n", "`SharedArena.release`")
    elsewhere = "    fn free(mut self, p: ptr<u8>, size: usize, align: usize) {\n        let class = size_class(size, align)\n        if class == 0 { return }\n        let (all, at)"
    text = once(text, elsewhere, elsewhere.replace(" {\n", ' {\n        own_give(self.heap.own, p.address(), size, "freeing (from another core) ")\n', 1), "`HeapElsewhere.free`")
    adopts = "    pub fn adopt(mut self, p: ptr<u8>, size: usize) {\n"
    text = once(text, adopts, adopts + "        own_adopt(self.own_id(), p.address())\n", "`Heap.adopt`")
    start = text.index("impl Alloc for Arena {\n")
    part = text[start:]
    for method, size, what in [("grow", "old", "growing "), ("free", "size", "freeing ")]:
        part, n = re.subn(rf"(\n    fn {method}\(mut self[^{{]*\{{\n)", lambda m: m[1] + f'        own_not_of_a_heap(p.address(), {size}, "{what}")\n', part, count=1)
        if n != 1:
            sys.exit(f"std/alloc.dream has no `Arena.{method}` of the kind this program changes")
    text = text[:start] + part
    text = once(text, "use std.orders\n", "use std.intrinsics.str_bytes\nuse std.orders\n", "import of `std.orders`")
    mark = '@lang("Heap")\n'
    text = once(text, mark, (BOOK % (WORD, str(told) + "\\0")).lstrip("\n") + mark, "`Heap`")
    path.write_text(text)


def main():
    if len(sys.argv) < 2:
        sys.exit(f"usage: {pathlib.Path(sys.argv[0]).name} COMMAND [ARGS]")
    with tempfile.TemporaryDirectory(prefix="dream-own-blocks-") as home:
        std, told = pathlib.Path(home) / "std", pathlib.Path(home) / "told"
        shutil.copytree(ROOT / "std", std, ignore=shutil.ignore_patterns(".dream"))
        std_with_a_book(std, told)
        ended = subprocess.run(sys.argv[1:], env={**os.environ, "DREAM_STD": str(std)}).returncode
        if told.exists():
            print(told.read_text(), end="")
            sys.exit("a block went to the wrong place")
        sys.exit(ended)


if __name__ == "__main__":
    main()
