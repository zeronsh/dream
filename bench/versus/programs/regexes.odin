package main

import "core:fmt"
import "core:strings"
import "odin_common"

is_letter :: proc(b: u8) -> bool {
	return b >= 'a' && b <= 'z'
}

find_email :: proc(text: string, from: int) -> (start, end: int, ok: bool) {
	i := from
	for i < len(text) {
		for i < len(text) && !is_letter(text[i]) {
			i += 1
		}
		begin := i
		for i < len(text) && is_letter(text[i]) {
			i += 1
		}
		if i == len(text) || text[i] != '@' {
			continue
		}
		k := i + 1
		for k < len(text) && is_letter(text[k]) {
			k += 1
		}
		if k > i + 1 && strings.has_prefix(text[k:], ".com") {
			return begin, k + 4, true
		}
	}
	return
}

write_text :: proc(size: int) -> string {
	dice := odin_common.Dice{23}
	text := strings.builder_make(0, size + 64)
	for strings.builder_len(text) < size {
		letters := odin_common.roll(&dice, 8) + 1
		for _ in 0 ..< letters {
			strings.write_byte(&text, 'a' + u8(odin_common.roll(&dice, 26)))
		}
		switch odin_common.roll(&dice, 40) {
		case 0:
			strings.write_string(&text, "@example.com ")
		case 1:
			strings.write_string(&text, "@example.org ")
		case 2:
			strings.write_string(&text, "@nowhere ")
		case 3:
			strings.write_string(&text, ".\n")
		case:
			strings.write_byte(&text, ' ')
		}
	}
	return strings.to_string(text)
}

main :: proc() {
	text := write_text(odin_common.size(16000000))
	count, length: int
	h: u64
	for _ in 0 ..< 5 {
		at := 0
		for start, end in find_email(text, at) {
			count += 1
			length += end - start
			h = h * 31 + u64(text[start])
			at = end
		}
	}
	fmt.println(count, length, h)
}
