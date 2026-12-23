package main

import "base:intrinsics"
import "core:fmt"
import "odin_common"

tables: [8][256]u32

@(init)
make_tables :: proc "contextless" () {
	for i in 0 ..< 256 {
		c := u32(i)
		for _ in 0 ..< 8 {
			c = c >> 1 ~ 0xedb88320 if c & 1 != 0 else c >> 1
		}
		tables[0][i] = c
	}
	for i in 0 ..< 256 {
		for k in 1 ..< 8 {
			tables[k][i] = tables[k - 1][i] >> 8 ~ tables[0][tables[k - 1][i] & 255]
		}
	}
}

crc32 :: proc(data: []u8) -> u32 {
	c := max(u32)
	rest := data
	for len(rest) >= 8 {
		a := c ~ intrinsics.unaligned_load((^u32)(raw_data(rest)))
		c = tables[7][a & 255] ~ tables[6][a >> 8 & 255] ~ tables[5][a >> 16 & 255] ~ tables[4][a >> 24]
		c ~= tables[3][rest[4]] ~ tables[2][rest[5]] ~ tables[1][rest[6]] ~ tables[0][rest[7]]
		rest = rest[8:]
	}
	for b in rest {
		c = tables[0][(c ~ u32(b)) & 255] ~ c >> 8
	}
	return ~c
}

main :: proc() {
	data := make([]u8, odin_common.size(200000000))
	defer delete(data)
	for &b, i in data {
		b = u8(i * 31 + i >> 8)
	}
	fmt.printfln("%08x", crc32(data))
}
