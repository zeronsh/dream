package main

import (
	"fmt"
	"os"
	"runtime"
	"sort"
	"strconv"
	"sync"
	"sync/atomic"
	"time"
)

const crowds, crowd, turns, trips, mixed = 500, 1000, 200000, 200000, 40000

func report(name string, count int, d time.Duration) {
	fmt.Printf("%-28s%10.1f ns\n", name, float64(d.Nanoseconds())/float64(count))
}

//go:noinline
func compute(rounds uint64) uint64 {
	x := rounds | 1
	for i := uint64(0); i < rounds; i++ {
		x = x*6364136223846793005 + 1442695040888963407
	}
	return x
}

var sink atomic.Uint64

func use(x uint64) {
	if x == 0 {
		sink.Add(1)
	}
}

func roundsOfAMicro() uint64 {
	least := time.Duration(1 << 62)
	for i := 0; i < 20; i++ {
		start := time.Now()
		use(compute(1000000))
		least = min(least, time.Since(start))
	}
	return uint64(1000000000 / least.Nanoseconds())
}

func tree(depth int) int {
	if depth == 0 {
		return 1
	}
	c := make(chan int, 1)
	go func() { c <- tree(depth - 1) }()
	b := tree(depth - 1)
	return b + <-c
}

func percentiles(name string, all []int64) {
	sort.Slice(all, func(i, j int) bool { return all[i] < all[j] })
	at := func(p float64) float64 { return float64(all[int(float64(len(all))*p)]) / 1000 }
	fmt.Printf("%-28sp50 %.1f  p99 %.1f  p99.9 %.1f us\n", name, at(0.5), at(0.99), at(0.999))
}

func main() {
	cores := 4
	if len(os.Args) > 1 {
		cores, _ = strconv.Atoi(os.Args[1])
	}
	runtime.GOMAXPROCS(cores)
	micro := roundsOfAMicro()
	var g sync.WaitGroup

	start := time.Now()
	for i := 0; i < crowds; i++ {
		g.Add(crowd)
		for k := 0; k < crowd; k++ {
			go func() { g.Done() }()
		}
		g.Wait()
	}
	report("spawn from one task", crowds*crowd, time.Since(start))
	start = time.Now()
	if tree(20) != 1<<20 {
		panic("lost")
	}
	report("spawn as a tree", 1<<20, time.Since(start))

	start = time.Now()
	for i := 0; i < 4*cores; i++ {
		g.Add(1)
		go func() {
			for k := 0; k < turns; k++ {
				runtime.Gosched()
			}
			g.Done()
		}()
	}
	g.Wait()
	report("switch, times cores", 4*turns, time.Since(start))

	there, back := make(chan uint64, 1), make(chan uint64, 1)
	start = time.Now()
	go func() {
		for x := range there {
			back <- x
		}
	}()
	for i := uint64(0); i < trips; i++ {
		there <- i
		<-back
	}
	close(there)
	report("round trip of two tasks", trips, time.Since(start))

	limit := make(chan struct{}, 1000)
	start = time.Now()
	for i := 0; i < mixed; i++ {
		limit <- struct{}{}
		g.Add(1)
		go func() {
			if i%100 == 0 {
				use(compute(2000 * micro))
			} else {
				use(compute(5 * micro))
			}
			<-limit
			g.Done()
		}()
	}
	g.Wait()
	report("few long and many short", 1000, time.Since(start))

	waited := make([]int64, 5000)
	var over atomic.Bool
	for i := 0; i < 2*cores; i++ {
		g.Add(1)
		go func() {
			for !over.Load() {
				use(compute(3000 * micro))
				runtime.Gosched()
			}
			g.Done()
		}()
	}
	for i := range waited {
		time.Sleep(200 * time.Microsecond)
		begun := time.Now()
		g.Add(1)
		go func() { waited[i] = time.Since(begun).Nanoseconds(); g.Done() }()
	}
	over.Store(true)
	g.Wait()
	percentiles("begins beside long ones", waited)
}
