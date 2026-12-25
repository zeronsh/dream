import ctypes, sys, threading
from ctypes import CFUNCTYPE, POINTER, byref, c_char_p, c_int32, c_int64, c_void_p

lib = ctypes.CDLL(sys.argv[1])
def declared(name, result, *given):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, given
    return f
Tell, Call = CFUNCTYPE(None, c_char_p), CFUNCTYPE(None)
new = declared("desk_new", c_void_p)
free = declared("desk_free", None, c_void_p)
on_panic = declared("desk_on_panic", None, Tell)
hold = declared("desk_hold", c_int32, c_void_p, Call, POINTER(c_int64))
make = declared("desk_make", c_int32, c_void_p, Call, POINTER(c_int64))
add, read, once, other = (declared("desk_" + name, c_int32, c_void_p, POINTER(c_int64)) for name in ("add", "read", "once", "add_to_other"))
when, within = (declared("desk_" + name, c_int32, c_void_p, c_int64, POINTER(c_int64)) for name in ("when", "within"))

WHY = "panic: code that held this lock to change what it guards panicked at "
heard = []
tell = Tell(lambda text: heard.append(text.decode()))
on_panic(tell)
desk, n = new(), c_int64()
assert add(desk, byref(n)) == 0 and n.value == 1
answers = []
def asks(f, *given):
    own = c_int64()
    answers.append(f(desk, *given, byref(own)))
asleep = [threading.Thread(target=asks, args=a) for a in ((add,), (read,), (when, 77), (within, 77)) * 2]
def begins():
    for t in asleep:
        t.start()
begin = Call(begins)
assert hold(desk, begin, byref(n)) == -1
for t in asleep:
    t.join(60)
    assert not t.is_alive()
assert answers == [-1] * 8 and sum(h.startswith("panic: the holder at ") for h in heard) == 1 and sum(h.startswith(WHY) for h in heard) == 8
assert add(desk, byref(n)) == -1 and read(desk, byref(n)) == -1 and other(desk, byref(n)) == 0 and n.value == 1
nothing = Call(lambda: None)
assert make(desk, nothing, byref(n)) == -1 and heard[-1].startswith("panic: the maker at ")
assert once(desk, byref(n)) == 0 and n.value == 5
free(desk)
desk = new()
assert add(desk, byref(n)) == 0 and n.value == 1 and read(desk, byref(n)) == 0 and n.value == 1
free(desk)
print("ok")
