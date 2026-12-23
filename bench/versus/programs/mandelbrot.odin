package main

import "core:fmt"
import "odin_common"

escapes :: proc(cr, ci: f64, most: u32) -> u32 {
	zr, zi: f64
	for i in 0 ..< most {
		rr, ii := zr * zr, zi * zi
		if rr + ii > 4 {
			return i
		}
		zi = 2 * zr * zi + ci
		zr = rr - ii + cr
	}
	return most
}

main :: proc() {
	n := odin_common.size(1200)
	scale := 2 / f64(n)
	inside: u32
	total: u64
	for y in 0 ..< n {
		ci := f64(y) * scale - 1
		for x in 0 ..< n {
			steps := escapes(f64(x) * scale - 1.5, ci, 100)
			if steps == 100 {
				inside += 1
			}
			total += u64(steps)
		}
	}
	fmt.println(inside, total)
}
