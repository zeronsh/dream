package common

import "core:os"
import "core:strconv"

size :: proc(usual: int) -> int {
	if len(os.args) < 2 {
		return usual
	}
	n, _ := strconv.parse_int(os.args[1])
	return n
}

Dice :: struct {
	state: u64,
}

next :: proc(d: ^Dice) -> u64 {
	d.state = d.state * 6364136223846793005 + 1442695040888963407
	return d.state
}

roll :: proc(d: ^Dice, sides: u64) -> u64 {
	return (next(d) >> 33) % sides
}
