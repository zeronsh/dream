package main

import "core:fmt"
import "odin_common"

main :: proc() {
	size := odin_common.size(1000000)
	entries: map[u64]u64
	defer delete(entries)
	dice := odin_common.Dice{1}
	for i in 0 ..< size {
		entries[odin_common.next(&dice) >> 20] = u64(i)
	}
	found, sum: u64
	for round in 0 ..< u64(4) {
		dice = {1 + round % 2}
		for _ in 0 ..< size {
			if v, ok := entries[odin_common.next(&dice) >> 20]; ok {
				found += 1
				sum += v
			}
		}
	}
	dice = {1}
	for i in 0 ..< size {
		key := odin_common.next(&dice) >> 20
		if i % 2 == 0 {
			delete_key(&entries, key)
		} else {
			entries[key] += 1
		}
	}
	left: u64
	for k, v in entries {
		left += k ~ v
	}
	fmt.println(found, sum, len(entries), left)
}
