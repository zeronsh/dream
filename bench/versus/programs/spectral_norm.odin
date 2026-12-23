package main

import "core:fmt"
import "core:math"
import "odin_common"

entry :: #force_inline proc(i, j: int) -> f64 {
	return 1 / f64((i + j) * (i + j + 1) / 2 + i + 1)
}

times :: proc(x, out: []f64) {
	for &o, i in out {
		sum: f64
		for v, j in x {
			sum += entry(i, j) * v
		}
		o = sum
	}
}

times_transposed :: proc(x, out: []f64) {
	for &o, i in out {
		sum: f64
		for v, j in x {
			sum += entry(j, i) * v
		}
		o = sum
	}
}

main :: proc() {
	n := odin_common.size(2000)
	u, v, between := make([]f64, n), make([]f64, n), make([]f64, n)
	for &x in u {
		x = 1
	}
	for _ in 0 ..< 10 {
		times(u, between)
		times_transposed(between, v)
		times(v, between)
		times_transposed(between, u)
	}
	uv, vv: f64
	for a, i in u {
		uv += a * v[i]
		vv += v[i] * v[i]
	}
	fmt.printfln("%.9f", math.sqrt(uv / vv))
}
