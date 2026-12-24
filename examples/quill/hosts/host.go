package main

/*
#include "quill.h"
extern double rounded(double *given, size_t count, uint8_t *user);
static double passed_on(const double *given, size_t count, uint8_t *user) { return rounded((double *)given, count, user); }
static void define(Quill *q, const char *name, size_t len, uint32_t takes) { quill_define(q, name, len, takes, (HostCall){passed_on, 0}); }
*/
import "C"

import (
	"fmt"
	"math"
	"os"
	"runtime"
	"time"
	"unsafe"
)

//export rounded
func rounded(given *C.double, count C.size_t, user *C.uint8_t) C.double {
	return C.double(math.Floor(float64(*given) + 0.5))
}

type Quill struct{ at *C.Quill }

func text(s string) (*C.char, C.size_t) {
	return (*C.char)(unsafe.Pointer(unsafe.StringData(s))), C.size_t(len(s))
}
func New() *Quill {
	q := &Quill{C.quill_new()}
	runtime.SetFinalizer(q, func(q *Quill) { C.quill_free(q.at) })
	return q
}
func (q *Quill) check(code C.int32_t) error {
	if code == 0 {
		return nil
	}
	var size C.size_t
	why := C.quill_problem(q.at, &size)
	return fmt.Errorf("%s", C.GoStringN(why, C.int(size)))
}
func (q *Quill) Load(source string) error {
	at, size := text(source)
	return q.check(C.quill_load(q.at, at, size))
}
func (q *Quill) Show(source string) (string, error) {
	at, size := text(source)
	var shown *C.char
	var count C.size_t
	if err := q.check(C.quill_show(q.at, at, size, &shown, &count)); err != nil {
		return "", err
	}
	return C.GoStringN(shown, C.int(count)), nil
}
func (q *Quill) Call(name string, given ...float64) (float64, error) {
	at, size := text(name)
	var answer C.double
	err := q.check(C.quill_call(q.at, at, size, (*C.double)(unsafe.Pointer(unsafe.SliceData(given))), C.size_t(len(given)), &answer))
	return float64(answer), err
}
func must[T comparable](got T, err error, wanted T) {
	if err != nil || got != wanted {
		panic(fmt.Sprint(got, err, wanted))
	}
}

func main() {
	q := New()
	name, size := text("round")
	C.define(q.at, name, size, 1)
	script, err := os.ReadFile(os.Args[1])
	must(true, err, true)
	must(true, q.Load(string(script)), true)
	x, err := q.Call("fib", 20)
	must(x, err, 6765)
	x, err = q.Call("area", 2.5, 1.7)
	must(x, err, 4.3)
	shown, err := q.Show("greeting + \" Zoë\"")
	must(shown, err, "hello Zoë")
	must(q.Load("1 +").Error(), nil, "line 1: the text ends too early")
	must(true, q.Load("fn one() { 1 }"), true)
	begun := time.Now()
	for i := 0; i < 1000000; i++ {
		q.Call("one")
	}
	fmt.Fprintf(os.Stderr, "Go: a call %d ns\n", time.Since(begun).Nanoseconds()/1000000)
	fmt.Println("ok")
}
