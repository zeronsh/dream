package main

import "core:encoding/json"
import "core:fmt"
import "core:slice"
import "core:strconv"
import "core:strings"
import "odin_common"

Stats :: struct {
	count:    u64,
	total_ms: u64,
	max_ms:   u32,
	slow:     u64,
}

Path :: struct {
	path:  string,
	stats: Stats,
}

Report :: struct {
	skipped: u64,
	all:     Stats,
	paths:   []Path,
}

add :: proc(s: ^Stats, ms: u32) {
	s.count += 1
	s.total_ms += u64(ms)
	s.max_ms = max(s.max_ms, ms)
	if ms >= 900 {
		s.slow += 1
	}
}

parse :: proc(line: string) -> (path: string, ms: u32, ok: bool) {
	first := strings.index_byte(line, ' ')
	if first < 0 {
		return
	}
	rest := line[first + 1:]
	second := strings.index_byte(rest, ' ')
	if second < 0 {
		return
	}
	n := strconv.parse_uint(rest[second + 1:], 10) or_return
	return rest[:second], u32(n), true
}

analyze :: proc(text: string) -> (report: Report) {
	paths: map[string]Stats
	defer delete(paths)
	rest := text
	for line in strings.split_lines_iterator(&rest) {
		path, ms, ok := parse(line)
		if !ok {
			report.skipped += u64(len(line) > 0)
			continue
		}
		add(&report.all, ms)
		_, stats, _, _ := map_entry(&paths, path)
		add(stats, ms)
	}
	sorted := make([dynamic]Path, 0, len(paths))
	for path, stats in paths {
		append(&sorted, Path{path, stats})
	}
	slice.sort_by(sorted[:], proc(a, b: Path) -> bool {return a.path < b.path})
	report.paths = sorted[:]
	return
}

write_log :: proc(count: int) -> string {
	methods := [?]string{"GET", "POST", "PUT", "DELETE"}
	parts := [?]string{"users", "orders", "cart", "search", "login", "items", "static", "health"}
	dice := odin_common.Dice{7}
	text: strings.Builder
	for _ in 0 ..< count {
		strings.write_string(&text, methods[odin_common.roll(&dice, 4)])
		strings.write_string(&text, " /")
		strings.write_string(&text, parts[odin_common.roll(&dice, 8)])
		strings.write_byte(&text, '/')
		strings.write_string(&text, parts[odin_common.roll(&dice, 8)])
		if odin_common.roll(&dice, 100) == 0 {
			strings.write_string(&text, " broken\n")
		} else {
			strings.write_byte(&text, ' ')
			strings.write_u64(&text, odin_common.roll(&dice, 1000))
			strings.write_byte(&text, '\n')
		}
	}
	return strings.to_string(text)
}

main :: proc() {
	text := write_log(odin_common.size(1500000))
	out, _ := json.marshal(analyze(text))
	fmt.println(string(out))
}
