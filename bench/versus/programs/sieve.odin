package main

import "core:fmt"
import "odin_common"

primes :: proc(limit: int) -> (count: int) {
	composite := make([]bool, limit + 1)
	defer delete(composite)
	for i in 2 ..= limit {
		if composite[i] {
			continue
		}
		count += 1
		for k := i * i; k <= limit; k += i {
			composite[k] = true
		}
	}
	return
}

main :: proc() {
	fmt.println(primes(odin_common.size(20000000)))
}
