package main

import "core:fmt"
import "core:slice"
import "odin_common"

digest :: proc(xs: []i64) -> (h: u64) {
	for x in xs {
		h = h * 31 + u64(x)
	}
	return
}

next :: proc(dice: ^odin_common.Dice) -> u64 {
	state := odin_common.next(dice)
	return state ~ state >> 29
}

main :: proc() {
	count := odin_common.size(1000000)
	dice := odin_common.Dice{5}
	wide, narrow, nearly := make([]i64, count), make([]i64, count), make([]i64, count)
	for &x in wide {
		x = i64(next(&dice))
	}
	for &x in narrow {
		x = i64(next(&dice) % 1000000)
	}
	for &x, i in nearly {
		x = i64(next(&dice) % 1000000) if i % 100 == 0 else i64(i)
	}
	slice.sort(wide)
	slice.sort(narrow)
	slice.sort(nearly)
	fmt.println(digest(wide), digest(narrow), digest(nearly))
}
