package main

import "core:container/lru"
import "core:fmt"
import "odin_common"

main :: proc() {
	cache: lru.Cache(u64, u64)
	lru.init(&cache, 20000)
	dice := odin_common.Dice{3}
	hits, sum: u64
	for i in 0 ..< odin_common.size(5000000) {
		wide := odin_common.roll(&dice, 100000)
		key := wide * wide / 100000
		if v, ok := lru.get(&cache, key); ok {
			hits += 1
			sum += v
		} else {
			lru.set(&cache, key, u64(i))
		}
	}
	fmt.println(hits, sum)
}
