package main

import "core:encoding/json"
import "core:fmt"
import "core:mem/virtual"
import "odin_common"

Position :: struct {
	x, y: f64,
}

Address :: struct {
	street:   string,
	number:   u32,
	position: Position,
}

Account :: struct {
	id:      u64,
	name:    string,
	email:   string,
	active:  bool,
	balance: f64,
	tags:    []string,
	home:    Address,
}

NAMES := [?]string{"Ada", "Grace", "Edsger", "Barbara", "Donald", "Tony", "Leslie", "Frances"}
TAGS := [?]string{"admin", "staff", "beta", "partner", "trial", "archived \"old\""}

accounts :: proc(count: int) -> []Account {
	dice := odin_common.Dice{11}
	list := make([]Account, count)
	for &a, id in list {
		a.id = u64(id)
		a.name = NAMES[odin_common.roll(&dice, 8)]
		a.tags = make([]string, odin_common.roll(&dice, 4))
		for &t in a.tags {
			t = TAGS[odin_common.roll(&dice, 6)]
		}
		a.balance = f64(odin_common.roll(&dice, 1000000)) / 100
		a.home.street = "Main Street"
		a.home.number = u32(odin_common.roll(&dice, 300))
		a.home.position.x = f64(odin_common.roll(&dice, 36000)) / 100 - 180
		a.home.position.y = f64(odin_common.roll(&dice, 18000)) / 100 - 90
		a.email = fmt.aprintf("%s%d@example.com", a.name, id)
		a.active = odin_common.roll(&dice, 2) == 1
	}
	return list
}

main :: proc() {
	arena: virtual.Arena
	_ = virtual.arena_init_growing(&arena)
	heap := context.allocator
	text: []byte
	{
		context.allocator = virtual.arena_allocator(&arena)
		defer virtual.arena_free_all(&arena)
		text, _ = json.marshal(accounts(odin_common.size(100000)), {}, heap)
	}
	total: f64
	tags, east, length: int
	for _ in 0 ..< 4 {
		context.allocator = virtual.arena_allocator(&arena)
		defer virtual.arena_free_all(&arena)
		parsed: []Account
		if err := json.unmarshal(text, &parsed); err != nil {
			fmt.println("broken", err)
			return
		}
		for a in parsed {
			if a.active {
				total += a.balance
			}
			tags += len(a.tags)
			if a.home.position.x > 0 {
				east += 1
			}
		}
		again, _ := json.marshal(parsed)
		length += len(again)
	}
	fmt.printfln("%d %.2f %d %d", length, total, tags, east)
}
