package main

import "core:fmt"
import "odin_common"

flips :: proc(perm: [16]u8) -> (count: u32) {
	p := perm
	for p[0] != 0 {
		lo, hi := 0, int(p[0])
		for lo < hi {
			p[lo], p[hi] = p[hi], p[lo]
			lo += 1
			hi -= 1
		}
		count += 1
	}
	return
}

main :: proc() {
	n := odin_common.size(10)
	perm: [16]u8
	for i in 0 ..< n {
		perm[i] = u8(i)
	}
	count: [16]int
	most: u32
	checksum: i64
	index: u32
	r := n
	turns: for {
		for ; r > 1; r -= 1 {
			count[r - 1] = r
		}
		f := flips(perm)
		most = max(most, f)
		checksum += i64(f) if index % 2 == 0 else -i64(f)
		index += 1
		for {
			if r == n {
				break turns
			}
			first := perm[0]
			for i in 0 ..< r {
				perm[i] = perm[i + 1]
			}
			perm[r] = first
			count[r] -= 1
			if count[r] > 0 {
				break
			}
			r += 1
		}
	}
	fmt.printfln("%d\nPfannkuchen(%d) = %d", checksum, n, most)
}
