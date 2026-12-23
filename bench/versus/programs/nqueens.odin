package main

import "core:fmt"
import "odin_common"

place :: proc(all, columns, left, right: u32) -> (found: u64) {
	if columns == all {
		return 1
	}
	free := all & ~(columns | left | right)
	for free != 0 {
		bit := free & -free
		free ~= bit
		found += place(all, columns | bit, (left | bit) << 1, (right | bit) >> 1)
	}
	return
}

main :: proc() {
	n := odin_common.size(13)
	fmt.println(place(u32(1) << uint(n) - 1, 0, 0, 0))
}
