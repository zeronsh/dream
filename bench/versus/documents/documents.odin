package main

import "core:encoding/json"
import "core:fmt"
import "core:mem/virtual"
import "core:os"
import "core:strings"
import "core:text/regex"
import "core:time"

User :: struct {screen_name: string, followers_count: u64}
Status :: struct {id: u64, text: string, user: User, retweet_count: u64}
Timeline :: struct {statuses: []Status}

size :: proc(v: json.Value) -> u64 {
	#partial switch x in v {
	case json.Array: return u64(len(x))
	case json.Object: return u64(len(x))
	}
	return 1
}

whole :: proc(text: string, turns: int, key: string) -> (sum: u64) {
	room: virtual.Arena
	_ = virtual.arena_init_growing(&room, 64 << 20)
	context.allocator = virtual.arena_allocator(&room)
	for _ in 0 ..< turns {
		free_all(context.allocator)
		v, _ := json.parse_string(text, parse_integers = true)
		sum += size(v)
		if inner, ok := v.(json.Object)[key]; ok do sum += size(inner)
	}
	return
}

count :: proc(text, pattern: string) -> (sum: u64) {
	it, _ := regex.create_iterator(text, pattern)
	for found in regex.match(&it) do sum += u64(found.pos[0][1] - found.pos[0][0])
	return
}

main :: proc() {
	what := os.args[1]
	name := "../sources/simdjson-data/jsonexamples/twitter.json"
	switch what {
	case "json_citm": name = "../sources/simdjson-data/jsonexamples/citm_catalog.json"
	case "json_canada": name = "../sources/simdjson-data/jsonexamples/canada.json"
	}
	if strings.has_prefix(what, "regex") do name = "words.txt"
	data, _ := os.read_entire_file(fmt.tprintf("%s/%s", os.args[2], name), context.allocator)
	text := string(data)
	from := time.tick_now()
	sum: u64
	switch what {
	case "json_twitter": sum = whole(text, 50, "statuses")
	case "json_citm": sum = whole(text, 20, "events")
	case "json_canada": sum = whole(text, 10, "features")
	case "json_typed":
		room: virtual.Arena
		_ = virtual.arena_init_growing(&room, 16 << 20)
		context.allocator = virtual.arena_allocator(&room)
		for _ in 0 ..< 50 {
			free_all(context.allocator)
			t: Timeline
			_ = json.unmarshal_string(text, &t)
			for s in t.statuses do sum += s.user.followers_count + s.retweet_count + u64(len(s.user.screen_name) + len(s.text))
		}
	case "json_write":
		v, _ := json.parse_string(text, parse_integers = true)
		from = time.tick_now()
		for _ in 0 ..< 50 {
			out, _ := json.marshal(v)
			sum += u64(len(out) > 400000)
			delete(out)
		}
	case "regex_choice": sum = count(text, "quophaka|terranne|velyl|suranbur")
	case "regex_word": sum = count(text, `[a-z]+ranter\b`)
	case "regex_pair": sum = count(text, `\bka[a-z]* lo[a-z]*\b`)
	case: return
	}
	fmt.printfln("%s %.3f ms", what, f64(time.tick_since(from)) / 1e6)
	fmt.eprintln(sum)
}
