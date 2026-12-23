package main

import "core:fmt"
import "core:os"
import "core:sync"
import "core:sync/chan"
import "core:thread"
import "core:time"

mix :: proc(start: u64, turns: int) -> u64 {
	x := start
	for _ in 0 ..< turns {
		x = x * 6364136223846793005 + 1442695040888963407
		x ~= x >> 29
	}
	return x
}

collatz :: proc(start: u64) -> u64 {
	x := start
	steps: u64
	for x != 1 {
		x = 3 * x + 1 if x & 1 == 1 else x >> 1
		steps += 1
	}
	return steps
}

line :: proc(name: string, count: f64, from: time.Tick, unit: string) {
	fmt.printfln("%s %.3f %s", name, f64(time.tick_since(from)) / count, unit)
}

lock: sync.Mutex
count: u64

locker :: proc(n: int) {
	for _ in 0 ..< n {
		sync.lock(&lock)
		count += 1
		sync.unlock(&lock)
	}
}

feed :: proc(pipe: chan.Chan(u64), n: int) {
	for i in 0 ..< n do chan.send(pipe, u64(i))
	chan.close(pipe)
}

Job :: struct {
	items:     []u64,
	each:      proc(x: u64) -> u64,
	grain:     int,
	next:      int,
	sum:       u64,
	left:      sync.Wait_Group,
}

part :: proc(job: ^Job) {
	mine: u64
	for {
		at := sync.atomic_add(&job.next, job.grain)
		if at >= len(job.items) do break
		for x in job.items[at:min(len(job.items), at + job.grain)] do mine += job.each(x)
	}
	sync.atomic_add(&job.sum, mine)
}

spread :: proc(pool: ^thread.Pool, items: []u64, grain: int, each: proc(x: u64) -> u64) -> u64 {
	job := Job{items = items, each = each, grain = grain}
	sync.wait_group_add(&job.left, 7)
	for _ in 0 ..< 7 {
		thread.pool_add_task(pool, context.allocator, proc(t: thread.Task) {
			job := cast(^Job)t.data
			part(job)
			sync.wait_group_done(&job.left)
		}, &job)
	}
	part(&job)
	sync.wait_group_wait(&job.left)
	for _ in thread.pool_pop_done(pool) {}
	return job.sum
}

main :: proc() {
	what := os.args[1]
	total: u64
	from := time.tick_now()
	switch what {
	case "thread_start":
		for _ in 0 ..< 10000 {
			t := thread.create_and_start(proc() {})
			thread.join(t)
			thread.destroy(t)
		}
		line(what, 1e7, from, "us")
	case "channel_of_threads":
		pipe, _ := chan.create(chan.Chan(u64), 64, context.allocator)
		t := thread.create_and_start_with_poly_data2(pipe, 1000000, feed)
		for x in chan.recv(pipe) do total += x
		thread.join(t)
		line(what, 1e6, from, "ns")
	case "lock_alone":
		locker(20000000)
		line(what, 2e7, from, "ns")
	case "lock_crowd":
		all: [8]^thread.Thread
		for &t in all do t = thread.create_and_start_with_poly_data(500000, locker)
		thread.join_multiple(..all[:])
		line(what, 4e6, from, "ns")
	case "spread_small", "spread_big", "spread_uneven":
		pool: thread.Pool
		thread.pool_init(&pool, context.allocator, 7)
		thread.pool_start(&pool)
		n := 64 if what == "spread_small" else 16000000 if what == "spread_big" else 2000000
		grain := 8 if n == 64 else 65536 if n == 16000000 else 1024
		each := collatz
		if n == 64 do each = proc(x: u64) -> u64 {return mix(x, 32)}
		if n == 16000000 do each = proc(x: u64) -> u64 {return mix(x, 4)}
		items := make([]u64, n)
		for &x, i in items do x = u64(i) + 1
		total = spread(&pool, items, grain, each)
		turns := 20000 if n == 64 else 5
		from = time.tick_now()
		for i in 0 ..< turns {
			items[0] = u64(i) + 1
			total += spread(&pool, items, grain, each)
		}
		line(what, 2e7 if n == 64 else 5e6, from, "us" if n == 64 else "ms")
	}
	fmt.eprintln(total + count)
}
