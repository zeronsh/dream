import ctypes, sys
from ctypes import POINTER, byref, c_char_p, c_double, c_int32, c_int64, c_size_t, c_uint32, c_uint64, c_void_p

lib = ctypes.CDLL(sys.argv[1])
def declared(name, result, *given):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, given
    return f
new = declared("tally_new", c_void_p)
add = declared("tally_add", c_int32, c_void_p, c_char_p, c_size_t, POINTER(c_uint64))
count = declared("tally_count", c_size_t, c_void_p)
joined = declared("tally_joined", c_void_p, c_void_p, c_char_p, c_size_t, POINTER(c_size_t))
counts = declared("tally_counts", c_int32, c_void_p, POINTER(POINTER(c_uint32)), POINTER(c_size_t))
end = declared("tally_end", c_size_t, c_void_p)
free = declared("tally_free", None, c_void_p)
risky = declared("tally_risky", c_int32, c_void_p, c_size_t, POINTER(c_uint64))
Tell = ctypes.CFUNCTYPE(None, c_char_p)
on_panic = declared("tally_on_panic", None, Tell)

t, n, size = new(), c_uint64(), c_size_t()
for i in range(3000):
    word = f"wörd{i % 30}".encode()
    assert add(t, word, len(word), byref(n)) == 0 and n.value == i // 30 + 1
assert add(t, b"", 0, byref(n)) == 1 and add(t, b"x" * 1001, 1001, byref(n)) == 2
assert count(t) == 30
text = ctypes.string_at(joined(t, b" ", 1, byref(size)), size.value).decode()
assert text.split(" ")[29] == "wörd29"
all = POINTER(c_uint32)()
assert counts(t, byref(all), byref(size)) == 0 and all[:size.value] == [100] * 30
assert end(t) == 30
heard = []
tell = Tell(lambda text: heard.append(text.decode()))
on_panic(tell)
t = new()
assert add(t, b"one", 3, byref(n)) == 0 and risky(t, 0, byref(n)) == 0 and n.value == 1
assert risky(t, 5, byref(n)) == -1 and heard[0].startswith("panic: index out of bounds") and "tally.dream:" in heard[0]
assert add(t, b"two", 3, byref(n)) == -1 and "was given up" in heard[1]
free(t)
together = declared("tally_together", c_int32, c_void_p, c_size_t, POINTER(c_size_t))
t = new()
assert add(t, b"one", 3, byref(n)) == 0
for i in range(200):
    assert together(t, 0, byref(size)) == -1 and len(heard) == 3 + i and heard[-1].startswith("panic: index out of bounds")
assert count(t) == 1
free(t)
print("ok")
