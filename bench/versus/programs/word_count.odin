package main

import "core:fmt"
import "core:slice"
import "core:strings"
import "odin_common"

SYLLABLES := [16]string{"ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl"}

Word :: struct {
	text:  string,
	count: u32,
}

write_text :: proc(size: int) -> string {
	dice := odin_common.Dice{42}
	text := strings.builder_make(0, size + 64)
	for strings.builder_len(text) < size {
		rarity := odin_common.roll(&dice, 4) + 1
		for _ in 0 ..< rarity {
			strings.write_string(&text, SYLLABLES[odin_common.roll(&dice, 16)])
		}
		strings.write_byte(&text, '\n' if odin_common.roll(&dice, 12) == 0 else ' ')
	}
	return strings.to_string(text)
}

main :: proc() {
	text := write_text(odin_common.size(16000000))
	counts: map[string]u32
	defer delete(counts)
	rest := text
	for word in strings.fields_iterator(&rest) {
		counts[word] += 1
	}
	words := make([dynamic]Word, 0, len(counts))
	for text, count in counts {
		append(&words, Word{text, count})
	}
	slice.sort_by(words[:], proc(a, b: Word) -> bool {
		return a.text < b.text if a.count == b.count else a.count > b.count
	})
	fmt.println(len(words), "different words")
	for w in words[:min(len(words), 10)] {
		fmt.println(w.count, w.text)
	}
}
