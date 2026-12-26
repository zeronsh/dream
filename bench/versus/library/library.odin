package main

import "core:bytes"
import "core:compress/gzip"
import "core:container/rbtree"
import "core:crypto/hash"
import "core:encoding/base64"
import "core:fmt"
import core_hash "core:hash"
import "core:hash/xxhash"
import "core:os"
import "core:slice"
import "core:strconv"
import "core:strings"
import "core:time"
import "core:unicode/utf8"

next :: #force_inline proc(state: ^u64) -> u64 {
	state^ = state^ * 6364136223846793005 + 1442695040888963407
	return state^
}

roll :: #force_inline proc(state: ^u64, sides: u64) -> u64 {
	return (next(state) >> 33) % sides
}

from: time.Tick
folder: string

load :: proc(name: string) -> string {
	data, _ := os.read_entire_file(fmt.tprintf("%s/%s", folder, name), context.allocator)
	return string(data)
}

texts :: proc(what: string) -> (sum: u64, known: bool) {
	name := "words.txt"
	switch what {
	case "utf8", "lower": name = "mixed.txt"
	case "read_ints", "write_ints": name = "ints.txt"
	case "read_floats", "write_floats": name = "floats.txt"
	}
	text := load(name)
	from = time.tick_now()
	switch what {
	case "lines": for line in strings.split_lines_iterator(&text) do sum += u64(len(line) & 1)
	case "count_words": for word in strings.fields_iterator(&text) do sum += u64(len(word) & 1)
	case "find": sum = u64(strings.count(text, "quophakaneter"))
	case "utf8": for i in 0 ..< 10 do sum += u64(utf8.valid_string(text[i:]))
	case "lower": sum = u64(len(strings.to_lower(text)))
	case "replace":
		out, _ := strings.replace_all(text, "ter", "x")
		sum = u64(len(out))
	case "read_ints": for line in strings.split_lines_iterator(&text) {
			x, _ := strconv.parse_i64_of_base(line, 10)
			sum += u64(x)
		}
	case "read_floats": for line in strings.split_lines_iterator(&text) {
			x, _ := strconv.parse_f64(line)
			sum ~= transmute(u64)x
		}
	case "write_ints":
		all: [dynamic]i64
		for line in strings.split_lines_iterator(&text) {
			x, _ := strconv.parse_i64_of_base(line, 10)
			append(&all, x)
		}
		out: strings.Builder
		from = time.tick_now()
		for x in all {
			strings.write_i64(&out, x)
			strings.write_byte(&out, '\n')
		}
		sum = u64(strings.builder_len(out))
	case "write_floats":
		all: [dynamic]f64
		for line in strings.split_lines_iterator(&text) {
			x, _ := strconv.parse_f64(line)
			append(&all, x)
		}
		out: strings.Builder
		from = time.tick_now()
		for x in all {
			strings.write_f64(&out, x, 'g')
			strings.write_byte(&out, '\n')
		}
		sum = u64(strings.builder_len(out) > 1000000)
	case: return 0, false
	}
	return sum, true
}

codecs :: proc(what: string) -> (sum: u64, known: bool) {
	data := transmute([]u8)load("words.gz" if what == "gunzip" else "words.txt")
	from = time.tick_now()
	switch what {
	case "gunzip":
		out: bytes.Buffer
		if gzip.load(data, &out) != nil do return 0, true
		sum = u64(bytes.buffer_length(&out))
	case "crc32": for i in 0 ..< 10 do sum = sum * 31 + u64(core_hash.crc32(data[i:]))
	case "sha256": sum = u64(hash.hash_bytes(.SHA256, data)[0])
	case "hash":
		for i in 0 ..< u64(10) do sum ~= xxhash.XXH3_64(data[i:], i)
		sum = u64(sum != 1)
	case "to_base64":
		coded, _ := base64.encode(data)
		sum = u64(len(coded))
	case "from_base64":
		coded, _ := base64.encode(data)
		from = time.tick_now()
		back, _ := base64.decode(coded)
		sum = u64(len(back))
	case: return 0, false
	}
	return sum, true
}

Record :: struct {
	key, place: u32,
	rest:       [3]u64,
}

sorts :: proc(what: string) -> u64 {
	n := 1000000
	dice: u64 = 1
	switch what {
	case "sort_strings":
		text := load("words.txt")
		all := make([]string, 500000)
		for &w in all do w, _ = strings.fields_iterator(&text)
		from = time.tick_now()
		slice.sort(all)
		return u64(len(all[250000]))
	case "sort_records":
		all := make([]Record, n)
		for &r, i in all do r = {u32(roll(&dice, 100000)), u32(i), {u64(i), u64(i), u64(i)}}
		from = time.tick_now()
		slice.stable_sort_by(all, proc(a, b: Record) -> bool {return a.key < b.key})
		return u64(all[n / 2].place)
	case "sort_floats":
		all := make([]f64, n)
		for &x in all do x = f64(next(&dice)) / 1e9
		from = time.tick_now()
		slice.sort(all)
		return u64(all[n / 2])
	}
	all := make([]u64, n)
	for &x, i in all {
		switch what {
		case "sort_random": x = next(&dice)
		case "sort_nearly": x = roll(&dice, u64(n)) if roll(&dice, 100) == 0 else u64(i)
		case: x = roll(&dice, 20)
		}
	}
	from = time.tick_now()
	slice.sort(all)
	return all[n / 2]
}

maps :: proc(what: string) -> (sum: u64) {
	n := 1000000
	dice: u64 = 1
	if what == "map_words" {
		text := load("words.txt")
		from = time.tick_now()
		counts: map[string]u64
		for word in strings.fields_iterator(&text) do counts[word] += 1
		return u64(len(counts))
	}
	m: map[u64]u64
	if what == "map_churn" {
		old: u64 = 1
		for i in 0 ..< u64(100000) do m[next(&dice) >> 1] = i
		from = time.tick_now()
		for i in 0 ..< u64(3000000) {
			_, had := delete_key(&m, next(&old) >> 1)
			sum += had
			m[next(&dice) >> 1] = i
		}
		return sum + u64(len(m))
	}
	for i in 0 ..< n do m[next(&dice) >> 1] = u64(i)
	if what == "map_insert" do return u64(len(m))
	from = time.tick_now()
	if what == "map_iterate" {
		for _ in 0 ..< 10 do for k, v in m do sum += k ~ v
		return
	}
	if what == "map_shuffled" {
		dice = 1
		keys := make([]u64, n)
		for &k in keys do k = next(&dice) >> 1
		asked := make([]u64, n)
		for &k, i in asked do k = keys[i * 611953 % n]
		from = time.tick_now()
		for _ in 0 ..< 2 do for k in asked do sum += m[k]
		return
	}
	for _ in 0 ..< 2 {
		dice = 1 if what == "map_hit" else 2
		for _ in 0 ..< n do sum += m[next(&dice) >> 1]
	}
	return
}

trees :: proc(what: string) -> (sum: u64, known: bool) {
	n := 500000
	dice: u64 = 1
	tree: rbtree.Tree(u64, u64)
	rbtree.init(&tree)
	for i in 0 ..< n do rbtree.find_or_insert(&tree, next(&dice) >> 1, u64(i))
	if what == "tree_insert" do return u64(rbtree.len(tree)), true
	if what == "tree_range" do return 0, false
	from = time.tick_now()
	dice = 1
	for _ in 0 ..< n {
		if v, ok := rbtree.find_value(tree, next(&dice) >> 1); ok do sum += v
	}
	return sum, true
}

main :: proc() {
	what := os.args[1]
	folder = os.args[2]
	from = time.tick_now()
	sum: u64
	known := true
	if strings.has_prefix(what, "sort") {
		sum = sorts(what)
	} else if strings.has_prefix(what, "map") {
		sum = maps(what)
	} else if strings.has_prefix(what, "tree") {
		sum, known = trees(what)
	} else if sum, known = codecs(what); !known {
		sum, known = texts(what)
	}
	if !known do return
	fmt.printfln("%s %.3f ms", what, f64(time.tick_since(from)) / 1e6)
	fmt.eprintln(sum)
}
