package main

import "core:fmt"
import "core:os"

Bad :: struct {
	at: u64,
}

Zero :: distinct u64
Big :: distinct u64
Fault :: union {
	Zero,
	Big,
}

@(require_results)
leaf :: #force_no_inline proc(x: u64) -> (u64, Maybe(Bad)) {
	if x == 0x1234567 {
		return 0, Bad{x}
	}
	return x * 0x9E3779B97F4A7C15, nil
}

@(require_results)
mid :: #force_no_inline proc(x: u64) -> (r: u64, err: Maybe(Bad)) {
	a := leaf(x) or_return
	b := leaf(a ~ 1) or_return
	return a + b, nil
}

@(require_results)
top :: #force_no_inline proc(x: u64) -> (r: u64, err: Maybe(Bad)) {
	a := mid(x) or_return
	b := mid(x + 1) or_return
	return a ~ b, nil
}

@(require_results)
risky :: #force_no_inline proc(x: u64) -> (u64, Fault) {
	if x % 3 == 0 {
		return 0, Zero(x)
	}
	if x % 3 == 1 {
		return 0, Big(x)
	}
	return x, nil
}

@(require_results)
pass :: #force_no_inline proc(x: u64) -> (r: u64, err: Fault) {
	a := risky(x) or_return
	return a + 1, nil
}

main :: proc() {
	h: u64 = 1
	if len(os.args) > 1 {
		for i in 0 ..< u64(200000000) {
			v, err := pass(i)
			switch e in err {
			case Zero:
				h += u64(e)
			case Big:
				h += u64(e) ~ 1
			case:
				h += v
			}
		}
	} else {
		for _ in 0 ..< 50000000 {
			v, err := top(h)
			if bad, failed := err.?; failed {
				v = bad.at
			}
			h = v
		}
	}
	fmt.println(h)
}
