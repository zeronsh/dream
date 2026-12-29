package main

import "core:container/priority_queue"
import "core:fmt"
import "core:math/bits"
import "core:mem/virtual"
import "core:os"
import "core:slice"
import "core:strings"
import "core:time"

next :: #force_inline proc(state: ^u64) -> u64 {
	state^ = state^ * 6364136223846793005 + 1442695040888963407
	return state^
}

roll :: #force_inline proc(state: ^u64, sides: u64) -> u64 {
	return (next(state) >> 33) % sides
}

Op :: enum u8 {Movi, Mov, Jeqi, Andi, Jz, Muli, Addi, Jmp, Shri, Jlt, Xor, Add, Halt}
Ins :: struct {op: Op, a, b, c: u8}

@(rodata)
CODE := [?]Ins {
	{.Movi, 1, 1, 0}, {.Mov, 2, 1, 0}, {.Jeqi, 2, 1, 9}, {.Andi, 3, 2, 1}, {.Jz, 3, 0, 3}, {.Muli, 2, 2, 3},
	{.Addi, 2, 2, 1}, {.Jmp, 0, 0, 1}, {.Shri, 2, 2, 1}, {.Addi, 4, 4, 1}, {.Xor, 5, 5, 2}, {.Jmp, 0, 0, 246},
	{.Addi, 1, 1, 1}, {.Add, 6, 6, 5}, {.Jlt, 1, 0, 242}, {.Halt, 0, 0, 0},
}

run_code :: #force_no_inline proc(code: [^]Ins, r: ^[256]u64) -> u64 {
	at := 0
	for {
		i := code[at]
		at += 1
		far := int(i8(i.c))
		switch i.op {
		case .Movi: r[i.a] = u64(i.b)
		case .Mov: r[i.a] = r[i.b]
		case .Jeqi: if r[i.a] == u64(i.b) do at += far
		case .Andi: r[i.a] = r[i.b] & u64(i.c)
		case .Jz: if r[i.a] == 0 do at += far
		case .Muli: r[i.a] = r[i.b] * u64(i.c)
		case .Addi: r[i.a] = r[i.b] + u64(i.c)
		case .Jmp: at += far
		case .Shri: r[i.a] = r[i.b] >> (i.c & 63)
		case .Jlt: if r[i.a] < r[i.b] do at += far
		case .Xor: r[i.a] = r[i.b] ~ r[i.c]
		case .Add: r[i.a] = r[i.b] + r[i.c]
		case .Halt: return r[4] ~ r[6]
		}
	}
}

Action :: struct {
	call: proc "contextless" (a, x: u64) -> u64,
	a:    u64,
}

callbacks :: proc() -> u64 {
	kinds := [4]proc "contextless" (a, x: u64) -> u64 {
		proc "contextless" (a, x: u64) -> u64 {return x + a},
		proc "contextless" (a, x: u64) -> u64 {return x ~ a},
		proc "contextless" (a, x: u64) -> u64 {return x * (a | 1)},
		proc "contextless" (a, x: u64) -> u64 {return bits.rotate_left64(x - a, 7)},
	}
	table := make([]Action, 64)
	dice, x: u64 = 9, 1
	for &t, i in table do t = {kinds[i % 4], next(&dice)}
	for i in 0 ..< u64(20000000) {
		act := &table[x >> 58]
		x = act.call(act.a, x) + i
	}
	return x
}

Circle :: struct {r: u32}
Square :: struct {a: u32}
Rect :: struct {w, h: u32}
Triangle :: struct {base, height: u32}
Shape :: union {Circle, Square, Rect, Triangle}

area :: proc(s: Shape) -> u64 {
	switch v in s {
	case Circle: return 3 * u64(v.r) * u64(v.r)
	case Square: return u64(v.a) * u64(v.a)
	case Rect: return u64(v.w) * u64(v.h)
	case Triangle: return u64(v.base) * u64(v.height) / 2
	}
	return 0
}

shapes :: proc() -> u64 {
	all := make([]Shape, 1000000)
	dice: u64 = 4
	for &s in all {
		kind, w, h := roll(&dice, 4), u32(roll(&dice, 100)) + 1, u32(roll(&dice, 100)) + 1
		switch kind {
		case 0: s = Circle{w}
		case 1: s = Square{w}
		case 2: s = Rect{w, h}
		case: s = Triangle{w, h}
		}
	}
	total: u64
	for round in 0 ..< u64(20) {
		for s in all do total += area(s) ~ round
	}
	return total
}

Node :: struct {
	key, value:  u64,
	left, right: ^Node,
}

tree :: proc() -> u64 {
	room: virtual.Arena
	_ = virtual.arena_init_growing(&room)
	context.allocator = virtual.arena_allocator(&room)
	dice: u64 = 11
	root := new_clone(Node{key = 1 << 63})
	for i in 0 ..< u64(300000) {
		key := next(&dice)
		at := &root
		for at^ != nil && at^.key != key do at = &at^.left if key < at^.key else &at^.right
		if at^ == nil do at^ = new_clone(Node{key = key, value = i})
	}
	dice = 11
	sum: u64
	for round in 0 ..< u64(600000) {
		key := next(&dice) ~ (round & 1)
		for n := root; n != nil; n = n.left if key < n.key else n.right {
			if n.key == key {
				sum += n.value
				break
			}
		}
	}
	return sum
}

Expr :: struct {
	kind, value: u64,
	left, right: ^Expr,
}

grow :: proc(dice: ^u64, depth: int) -> ^Expr {
	b := next(dice) >> 40
	if depth == 0 do return new_clone(Expr{value = b})
	left := grow(dice, depth - 1)
	right := grow(dice, depth - 1)
	return new_clone(Expr{kind = 1 + b % 3, left = left, right = right})
}

eval :: proc(e: ^Expr) -> u64 {
	if e.kind == 0 do return e.value
	a, b := eval(e.left), eval(e.right)
	switch e.kind {
	case 1: return a + b
	case 2: return a * b
	}
	return a ~ b
}

arena :: proc() -> u64 {
	room: virtual.Arena
	_ = virtual.arena_init_growing(&room, 4 << 20)
	context.allocator = virtual.arena_allocator(&room)
	dice, sum: u64 = 5, 0
	for _ in 0 ..< 100 {
		sum += eval(grow(&dice, 14))
		free_all(context.allocator)
	}
	return sum
}

NONE :: max(u32)
Cell :: struct {
	left, right:  u32,
	marked, live: bool,
}

Memory :: struct {
	cells:       []Cell,
	free, stack: [dynamic]u32,
	collected:   u64,
}

reach :: proc(m: ^Memory, at: u32) {
	if at == NONE || m.cells[at].marked do return
	m.cells[at].marked = true
	append(&m.stack, at)
}

collect :: #force_no_inline proc(m: ^Memory, roots: []u32) {
	for r in roots do reach(m, r)
	for len(m.stack) > 0 {
		c := m.cells[pop(&m.stack)]
		reach(m, c.left)
		reach(m, c.right)
	}
	for &c, i in m.cells {
		if c.marked {
			c.marked = false
		} else {
			if c.live {
				m.collected += 1
				c.live = false
			}
			append(&m.free, u32(i))
		}
	}
}

collector :: proc() -> u64 {
	m := Memory{cells = make([]Cell, 200000), free = make([dynamic]u32, 0, 200000), stack = make([dynamic]u32, 0, 200000)}
	slice.fill(m.cells, Cell{left = NONE, right = NONE})
	roots := make([]u32, 1000)
	slice.fill(roots, NONE)
	dice: u64 = 6
	for _ in 0 ..< 5000000 {
		if len(m.free) == 0 do collect(&m, roots)
		at := pop(&m.free)
		left := roots[roll(&dice, 1000)]
		right: u32 = NONE
		if roll(&dice, 4) == 0 do right = roots[roll(&dice, 1000)]
		if roll(&dice, 16) == 0 do left = NONE
		m.cells[at] = {left = left, right = right, live = true}
		roots[roll(&dice, 1000)] = at
		if roll(&dice, 3) == 0 do roots[roll(&dice, 1000)] = NONE
	}
	return m.collected
}

Entity :: struct {
	x, y, vx, vy: f32,
	id:           u32,
}

entity :: proc(dice: ^u64, id: u32) -> (e: Entity) {
	e.x = f32(roll(dice, 1000))
	e.y = f32(roll(dice, 1000))
	e.vx = (f32(roll(dice, 64)) - 32) / 16
	e.vy = (f32(roll(dice, 64)) - 32) / 16
	e.id = id
	return
}

bounce :: proc(#no_alias at, speed: [^]f32, n: int) {
	#no_bounds_check for i in 0 ..< n {
		p := at[i] + speed[i]
		speed[i] = -speed[i] if p < 0 || p > 1000 else speed[i]
		at[i] = p
	}
}

entities :: proc() -> u64 {
	world: #soa[dynamic]Entity
	dice: u64 = 8
	for i in 0 ..< u32(100000) do append(&world, entity(&dice, i))
	fresh: u32 = 100000
	for _ in 0 ..< 1000 {
		bounce(raw_data(world.x), raw_data(world.vx), len(world))
		bounce(raw_data(world.y), raw_data(world.vy), len(world))
		for _ in 0 ..< 100 {
			unordered_remove(&world, int(roll(&dice, u64(len(world)))))
			append(&world, entity(&dice, fresh))
			fresh += 1
		}
	}
	sum: u64
	for e in world do sum += u64(e.x + 2000) * u64(e.id) + u64(e.y + 2000)
	return sum
}

write_sum :: proc(out: ^strings.Builder, dice: ^u64, depth: int) {
	if depth == 0 || roll(dice, 8) == 0 {
		strings.write_u64(out, roll(dice, 100000))
		return
	}
	signs := "+-*"
	strings.write_byte(out, '(')
	write_sum(out, dice, depth - 1)
	strings.write_byte(out, ' ')
	strings.write_byte(out, signs[roll(dice, 3)])
	strings.write_byte(out, ' ')
	write_sum(out, dice, depth - 1)
	strings.write_byte(out, ')')
}

Reader :: struct {
	text: string,
	at:   int,
}

peek :: #force_inline proc(r: ^Reader) -> u8 {
	return r.text[r.at] if r.at < len(r.text) else 0
}

blank :: #force_inline proc(r: ^Reader) {
	for peek(r) == ' ' do r.at += 1
}

read_sum :: proc(r: ^Reader) -> u64 {
	a := read_product(r)
	for {
		blank(r)
		switch peek(r) {
		case '+':
			r.at += 1
			a += read_product(r)
		case '-':
			r.at += 1
			a -= read_product(r)
		case:
			return a
		}
	}
}

read_product :: proc(r: ^Reader) -> u64 {
	a := read_atom(r)
	for {
		blank(r)
		if peek(r) != '*' do return a
		r.at += 1
		a *= read_atom(r)
	}
}

read_atom :: proc(r: ^Reader) -> u64 {
	blank(r)
	if peek(r) == '(' {
		r.at += 1
		a := read_sum(r)
		blank(r)
		r.at += 1
		return a
	}
	n: u64
	for c := peek(r); c >= '0' && c <= '9'; c = peek(r) {
		n = n * 10 + u64(c - '0')
		r.at += 1
	}
	return n
}

parser :: proc(from: ^time.Tick) -> u64 {
	text: strings.Builder
	dice: u64 = 3
	for _ in 0 ..< 40 {
		write_sum(&text, &dice, 14)
		strings.write_byte(&text, '+')
	}
	strings.write_byte(&text, '0')
	from^ = time.tick_now()
	sum: u64
	for _ in 0 ..< 10 {
		r := Reader{text = strings.to_string(text)}
		sum = sum * 31 + read_sum(&r)
	}
	return sum
}

Rows :: struct {
	now:                                 enum {Plain, Quoted, Closing},
	column, number, total, fields, rows: u64,
}

end_field :: #force_inline proc(r: ^Rows) {
	if r.column == 2 do r.total += r.number
	r.number = 0
	r.fields += 1
	r.column += 1
	r.now = .Plain
}

feed :: proc(to: ^Rows, piece: []u8) {
	r := to^
	for b in piece {
		if r.now == .Quoted {
			if b == '"' do r.now = .Closing
			continue
		}
		switch b {
		case '"': r.now = .Quoted
		case ',': end_field(&r)
		case '\n':
			end_field(&r)
			r.column = 0
			r.rows += 1
		case: if r.column == 2 do r.number = r.number * 10 + u64(b - '0')
		}
	}
	to^ = r
}

stream :: proc(from: ^time.Tick) -> u64 {
	text: strings.Builder
	dice: u64 = 2
	for strings.builder_len(text) < 16000000 {
		a, b, c, d := roll(&dice, 1000), roll(&dice, 100000), roll(&dice, 1000000), roll(&dice, 10)
		fmt.sbprintf(&text, "name%d,\"a, \"\"quoted\"\" one %d\",%d,%d\n", a, b, c, d)
	}
	from^ = time.tick_now()
	rows: Rows
	for _ in 0 ..< 4 {
		all := text.buf[:]
		for len(all) > 0 {
			n := min(len(all), 65536)
			feed(&rows, all[:n])
			all = all[n:]
		}
	}
	return rows.total + rows.fields * 1000 + rows.rows
}

Timer :: struct {
	at, id: u64,
}

events :: proc() -> u64 {
	timers: priority_queue.Priority_Queue(Timer)
	priority_queue.init(&timers, proc(a, b: Timer) -> bool {return a.at < b.at || a.at == b.at && a.id < b.id}, priority_queue.default_swap_proc(Timer))
	dice: u64 = 12
	for id in 0 ..< u64(10000) do priority_queue.push(&timers, Timer{roll(&dice, 1000), id})
	count, sum: u64
	for _ in 0 ..< 3000000 {
		t := priority_queue.pop(&timers)
		wait: u64
		switch t.id % 3 {
		case 0:
			count += 1
			wait = roll(&dice, 1000) + 1
		case 1:
			sum += t.at
			wait = roll(&dice, 100) + 1
		case:
			sum ~= t.at * t.id
			wait = roll(&dice, 5000) + 1
		}
		priority_queue.push(&timers, Timer{t.at + wait, t.id})
	}
	return sum + count
}

Bounds :: [4]f32

placed :: #force_no_inline proc(m: [6]f32, b: Bounds) -> Bounds {
	x, y := m[0] * b[0] + m[2] * b[1] + m[4], m[1] * b[0] + m[3] * b[1] + m[5]
	w, h := b[2] - b[0], b[3] - b[1]
	ax, bx, ay, by := m[0] * w, m[2] * h, m[1] * w, m[3] * h
	return {x + min(ax, 0) + min(bx, 0), y + min(ay, 0) + min(by, 0), x + max(ax, 0) + max(bx, 0), y + max(ay, 0) + max(by, 0)}
}

common :: #force_no_inline proc(a, b: Bounds) -> (r: Bounds, some: bool) {
	r = {max(a[0], b[0]), max(a[1], b[1]), min(a[2], b[2]), min(a[3], b[3])}
	return r, r[0] < r[2] && r[1] < r[3]
}

boxes :: proc() -> u64 {
	all := make([]Bounds, 20000)
	dice: u64 = 21
	for &b in all {
		x, y := f32(roll(&dice, 1000)), f32(roll(&dice, 1000))
		right := x + f32(roll(&dice, 100) + 1)
		b = {x, y, right, y + f32(roll(&dice, 100) + 1)}
	}
	total: u64
	for round in 0 ..< u64(200) {
		turn := [6]f32{0.5, 0.25, -0.125, 0.75, f32(round & 31), 2}
		window := Bounds{100, 100, 500, 500 + f32(round)}
		area: f64
		for b in all {
			if r, some := common(placed(turn, b), window); some do area += f64(r[2] - r[0]) * f64(r[3] - r[1])
		}
		total += u64(area * 64) ~ round
	}
	return total
}

main :: proc() {
	what := os.args[1]
	sum: u64
	from := time.tick_now()
	switch what {
	case "interpreter":
		r: [256]u64
		r[0] = 100000
		sum = run_code(&CODE[0], &r)
	case "callbacks": sum = callbacks()
	case "shapes": sum = shapes()
	case "tree": sum = tree()
	case "arena": sum = arena()
	case "collector": sum = collector()
	case "entities": sum = entities()
	case "parser": sum = parser(&from)
	case "stream": sum = stream(&from)
	case "boxes": sum = boxes()
	case: sum = events()
	}
	fmt.printfln("%s %.3f ms", what, f64(time.tick_since(from)) / 1e6)
	fmt.eprintln(sum)
}
