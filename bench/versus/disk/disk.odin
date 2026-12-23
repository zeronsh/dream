package main

import "core:bufio"
import "core:fmt"
import "core:os"
import "core:strconv"
import "core:time"

FOLDERS :: 80
FILES :: 100
SIZE :: 2000
LARGE :: 256 << 20

told :: proc(name: string, from: ^time.Tick) {
	fmt.printfln("%s %f ms", name, time.duration_milliseconds(time.tick_since(from^)))
	from^ = time.tick_now()
}

walk :: proc(at: string) -> (total: i64) {
	w := os.walker_create(at)
	defer os.walker_destroy(&w)
	for info in os.walker_walk(&w) {
		if info.type != .Directory do total += info.size
	}
	return
}

main :: proc() {
	at := fmt.aprintf("%s/odin", os.args[2])
	os.remove_all(at)
	os.make_directory_all(at)
	room: [1000]byte
	block := make([]byte, 65536)
	for &b, i in block do b = byte(i % 251)
	sum: i64
	from := time.tick_now()
	for d in 0 ..< FOLDERS {
		os.make_directory(fmt.bprintf(room[:], "%s/d%d", at, d))
		for f in 0 ..< FILES do _ = os.write_entire_file(fmt.bprintf(room[:], "%s/d%d/f%d", at, d, f), block[:SIZE])
	}
	told("write_small", &from)
	for _ in 0 ..< 5 do sum += walk(at)
	told("walk", &from)
	for _ in 0 ..< 5 do for d in 0 ..< FOLDERS do for f in 0 ..< FILES {
		text, _ := os.read_entire_file(fmt.bprintf(room[:], "%s/d%d/f%d", at, d, f), context.allocator)
		defer delete(text)
		sum += i64(len(text)) + i64(text[f])
	}
	told("read_small", &from)
	os.remove_all(at)
	told("remove_small", &from)
	os.make_directory_all(at)
	large, copy, lines := fmt.aprintf("%s/large", at), fmt.aprintf("%s/copy", at), fmt.aprintf("%s/lines", at)
	from = time.tick_now()
	{
		file, _ := os.create(large)
		defer os.close(file)
		for _ in 0 ..< LARGE / len(block) do os.write(file, block)
	}
	told("write_large", &from)
	{
		file, _ := os.open(large)
		defer os.close(file)
		for {
			n, _ := os.read(file, block)
			if n <= 0 do break
			sum += i64(n) + i64(block[0])
		}
	}
	told("read_large", &from)
	os.copy_file(copy, large)
	told("copy_large", &from)
	info, _ := os.stat(copy, context.allocator)
	sum += info.size
	from = time.tick_now()
	{
		file, _ := os.create(lines)
		defer os.close(file)
		out: bufio.Writer
		bufio.writer_init(&out, os.to_stream(file), 65536)
		defer bufio.writer_destroy(&out)
		digits: [32]byte
		for i in 0 ..< 3000000 {
			bufio.writer_write_string(&out, "line ")
			bufio.writer_write_string(&out, strconv.write_int(digits[:], i64(i), 10))
			bufio.writer_write_byte(&out, '\n')
		}
		bufio.writer_flush(&out)
	}
	told("write_lines", &from)
	info, _ = os.stat(lines, context.allocator)
	sum += info.size
	os.remove_all(at)
	fmt.eprintln(sum)
}
