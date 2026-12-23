package main

import "core:fmt"
import "core:slice"
import "odin_common"

main :: proc() {
	count := odin_common.size(300000)
	dice := odin_common.Dice{9}
	words := make([]string, count)
	for &w in words {
		text := make([]u8, odin_common.roll(&dice, 16) + 4)
		for &b in text {
			b = 'a' + u8(odin_common.roll(&dice, 26))
		}
		w = string(text)
	}
	slice.sort(words)
	h: u64
	for w in words {
		h = h * 31 + (u64(w[0]) * 256 + u64(w[3])) + u64(len(w))
	}
	fmt.println(words[0], words[count / 2], words[count - 1], h)
}
