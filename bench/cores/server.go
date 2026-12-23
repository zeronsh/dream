package main

import (
	"encoding/binary"
	"io"
	"net"
	"os"
	"runtime"
	"strconv"
)

//go:noinline
func compute(rounds uint32) uint64 {
	x := uint64(rounds) | 1
	for i := uint32(0); i < rounds; i++ {
		x = (x^x>>29)*6364136223846793005 + 1442695040888963407
	}
	return x
}

func answer(c net.Conn) {
	defer c.Close()
	var block [8]byte
	for {
		if _, err := io.ReadFull(c, block[:]); err != nil {
			return
		}
		if compute(binary.LittleEndian.Uint32(block[:])) == 0 {
			panic("zero")
		}
		if _, err := c.Write(block[:]); err != nil {
			return
		}
	}
}

func main() {
	cores := 4
	if len(os.Args) > 1 {
		cores, _ = strconv.Atoi(os.Args[1])
	}
	runtime.GOMAXPROCS(cores)
	l, err := net.Listen("tcp", "127.0.0.1:4710")
	if err != nil {
		panic(err)
	}
	for {
		c, err := l.Accept()
		if err != nil {
			panic(err)
		}
		go answer(c)
	}
}
