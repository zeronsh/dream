package main

import "base:runtime"
import "core:fmt"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:time"

next :: proc(state: ^u64) -> u64 {
	state^ = state^ * 6364136223846793005 + 1442695040888963407
	return state^
}

roll :: proc(state: ^u64, sides: u64) -> u64 {
	return (next(state) >> 33) % sides
}

now :: proc() -> i64 {
	return time.tick_now()._nsec
}

report :: proc(name: string, each: []u32, from: i64) {
	total := f64(now() - from)
	n := len(each)
	slice.sort(each)
	fmt.printfln("%s/mean %.3f ns", name, total / f64(n))
	fmt.printfln("%s/one_in_1000 %d ns", name, each[n - 1 - n / 1000])
	fmt.printfln("%s/one_in_1000000 %d ns", name, each[n - 1 - n / 1000000])
	fmt.printfln("%s/worst %.1f us", name, f64(each[n - 1]) / 1000)
}

slots :: proc(n: int) -> []u32 {
	each := make([]u32, n)
	slice.fill(each, 1)
	return each
}

maps :: proc() {
	each := slots(2000000)
	m: map[u64]u64
	dice: u64 = 1
	from := now()
	before := from
	for &slot in each {
		m[next(&dice) >> 20] = 1
		t := now()
		slot = u32(t - before)
		before = t
	}
	report("map_insert", each, from)
	if len(m) == 0 do fmt.println("empty")
}

lists :: proc() {
	each := slots(4000000)
	list: [dynamic]i64
	from := now()
	before := from
	for &slot in each {
		append(&list, before)
		t := now()
		slot = u32(t - before)
		before = t
	}
	report("list_push", each, from)
	if len(list) == 0 do fmt.println("empty")
}

size :: proc(dice: ^u64) -> int {
	if roll(dice, 1000) == 0 {
		return int(65536 + roll(dice, 1 << 20))
	}
	kind := u64(16) << roll(dice, 9)
	return int(kind + roll(dice, kind))
}

allocs :: proc() {
	each := slots(2000000)
	held := make([][]u8, 100000)
	dice: u64 = 7
	from := now()
	before := from
	for &slot in each {
		at := roll(&dice, 100000)
		block, _ := runtime.mem_alloc_non_zeroed(size(&dice), 1)
		block[0] = 1
		delete(held[at])
		held[at] = block
		t := now()
		slot = u32(t - before)
		before = t
	}
	report("allocate_and_free", each, from)
}

sleeps :: proc() {
	each: [300]i64
	for &late in each {
		before := now()
		time.sleep(time.Millisecond)
		late = now() - before - 1000000
	}
	slice.sort(each[:])
	fmt.printfln("sleep_late/typical %.1f us", f64(each[150]) / 1000)
	fmt.printfln("sleep_late/one_in_100 %.1f us", f64(each[297]) / 1000)
}

filled :: proc(dice: ^u64, round: u64) -> []u8 {
	kind := u64(16) << ((roll(dice, 5) + round) % 7)
	block, _ := runtime.mem_alloc_non_zeroed(int(kind + roll(dice, kind)), 1)
	slice.fill(block, 1)
	return block
}

resident :: proc(name: string) {
	data, _ := os.read_entire_file("/proc/self/statm", context.temp_allocator)
	words := strings.split(string(data), " ", context.temp_allocator)
	pages, _ := strconv.parse_f64(words[1])
	fmt.printfln("%s %.1f MB", name, pages * 4096 / 1048576)
}

change :: proc() {
	dice: u64 = 5
	held := make([][]u8, 500000)
	for &one in held do one = filled(&dice, 0)
	resident("filled")
	from := now()
	for round in 1 ..= u64(12) {
		for _ in 0 ..< 250000 {
			at := roll(&dice, 500000)
			fresh := filled(&dice, round)
			delete(held[at])
			held[at] = fresh
		}
	}
	fmt.printfln("change_time %.2f ns", f64(now() - from) / 3e6)
	resident("after_change")
	for one, i in held do if i % 10 != 0 do delete(one)
	resident("a_tenth_kept")
	for one, i in held do if i % 10 == 0 do delete(one)
	delete(held)
	time.sleep(300 * time.Millisecond)
	resident("all_freed")
}

main :: proc() {
	switch os.args[1] {
	case "map":
		maps()
	case "list":
		lists()
	case "alloc":
		allocs()
	case "list_prepared", "alloc_prepared":
	case "sleep":
		sleeps()
	case:
		change()
	}
}
