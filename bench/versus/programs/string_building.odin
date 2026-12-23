package main

import "core:fmt"
import "core:strings"
import "odin_common"

page :: proc(rows: int, seed: u64) -> string {
	dice := odin_common.Dice{seed}
	out: strings.Builder
	strings.write_string(&out, "<table>\n")
	for i in 0 ..< rows {
		state := odin_common.next(&dice)
		kind := "even" if state >> 40 & 1 == 0 else "odd"
		fmt.sbprintf(&out, "<tr class=\"%s\"><td>%d</td><td>%d</td><td>", kind, i, state >> 33)
		for k in 0 ..< uint(4) {
			if k > 0 {
				strings.write_byte(&out, ',')
			}
			fmt.sbprintf(&out, "%02x", state >> (k * 8) & 255)
		}
		strings.write_string(&out, "</td></tr>\n")
	}
	strings.write_string(&out, "</table>\n")
	return strings.to_string(out)
}

main :: proc() {
	rows := odin_common.size(200000)
	length, commas: int
	h: u64
	for seed in 1 ..= u64(10) {
		text := page(rows, seed)
		defer delete(text)
		length += len(text)
		for i in 0 ..< len(text) {
			commas += int(text[i] == ',')
			h = h * 31 + u64(text[i])
		}
	}
	fmt.println(length, commas, h)
}
