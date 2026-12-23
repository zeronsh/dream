package main

import "core:fmt"
import "odin_common"

filled :: proc(n: int, seed: f64) -> []f64 {
	m := make([]f64, n * n)
	for i in 0 ..< n {
		for j in 0 ..< n {
			m[i * n + j] = seed * (f64(i) - f64(j)) * f64(i + j)
		}
	}
	return m
}

multiply :: proc(a, b, c: []f64, n: int) {
	for i in 0 ..< n {
		row := c[i * n:][:n]
		for k in 0 ..< n {
			x := a[i * n + k]
			other := b[k * n:][:n]
			#no_bounds_check for j in 0 ..< n {
				row[j] += x * other[j]
			}
		}
	}
}

main :: proc() {
	n := odin_common.size(500)
	seed := 1 / f64(n) / f64(n)
	a, b, c := filled(n, seed), filled(n, seed), make([]f64, n * n)
	multiply(a, b, c, n)
	trace: f64
	for i in 0 ..< n {
		trace += c[i * n + i]
	}
	fmt.printfln("%.9f %.9f", c[n / 2 * n + n / 2], trace)
}
