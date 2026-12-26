import ctypes, sys
from ctypes import CFUNCTYPE, POINTER, Structure, byref, c_char_p, c_float, c_int32, c_int64, c_size_t, c_uint8, c_uint32

lib = ctypes.CDLL(sys.argv[1])
class Body(Structure):
    _fields_ = [("x", c_float), ("y", c_float), ("hits", c_uint32), ("left", c_uint32)]
LIMIT = 2147483647
def call(name, *given):
    f = getattr(lib, "seen_" + name)
    f.restype = c_int32
    return f(*given)
def lent(kind, xs):
    own = (kind * max(len(xs), 1))(*xs)
    return own, c_size_t(len(xs))
Tell = CFUNCTYPE(None, c_char_p)
state, state_len = lent(c_int32, [0])
heard = []
tell = Tell(lambda text: heard.append((text.decode().split(" at ")[0], state[0])))
lib.seen_on_panic.restype = None
lib.seen_on_panic(tell)
xs, xs_len = lent(c_int32, [5, 6, 7])
out = c_int32()
for at, want in ((3, 1), (2, 2)):
    assert call("twice", state, state_len, xs, xs_len, c_size_t(at), byref(out)) == -1
    assert state[0] == want and heard[-1][1] == want, (at, state[0], heard[-1])
assert call("twice", state, state_len, xs, xs_len, c_size_t(1), byref(out)) == 0 and state[0] == 3 and out.value == 13
for n in (1, 2, 3, 7, 8, 9, 31, 64, 100, 257):
    for stop in sorted({0, 1, n // 2, n - 1} & set(range(n))):
        done, done_len = lent(c_int64, [0])
        many, many_len = lent(c_int64, [9 if i == stop else 1 for i in range(n)])
        assert call("counted", done, done_len, many, many_len, c_int64(5)) == -1 and done[0] == stop, (n, stop, done[0])
        total, total_len = lent(c_int32, [LIMIT - stop, 0])
        ones, ones_len = lent(c_int32, [1] * n)
        assert call("total", total, total_len, ones, ones_len) == -1 and list(total) == [LIMIT, stop + 1], (n, stop, list(total))
        to, to_len = lent(c_int32, [-1] * n)
        assert call("copied", to, c_size_t(stop), ones, ones_len, ones_len) == -1 and list(to) == [1] * stop + [-1] * (n - stop), (n, stop, list(to))
        some, some_len = lent(c_int32, [LIMIT if i == stop else i for i in range(n)])
        to, to_len = lent(c_int32, [-1] * n)
        assert call("scaled", to, to_len, some, some_len, c_int32(3)) == -1 and list(to) == [i * 3 for i in range(stop)] + [-1] * (n - stop), (n, stop, list(to))
        bytes_, bytes_len = lent(c_uint8, [0] * 16)
        places, places_len = lent(c_uint32, [16 if i == stop else 5 for i in range(n)])
        assert call("filled", bytes_, bytes_len, places, places_len) == -1 and list(bytes_) == [(stop + 1) % 256, 0, 0, 0, 0, 255 * (stop > 0)] + [0] * 10, (n, stop, list(bytes_))
        bodies = (Body * n)(*[Body(i, 1, i, 0 if i == stop else 9) for i in range(n)])
        assert call("bodies", bodies, c_size_t(n), c_float(2)) == -1
        for i, b in enumerate(bodies):
            want = (i + 2, i + 3, i + 1, 0 if i == stop else 8) if i <= stop else (i, 1, i, 9)
            assert (b.x, b.y, b.hits, b.left) == want, (n, stop, i, (b.x, b.y, b.hits, b.left), want)
lib.seen_steps.restype = POINTER(c_int64)
steps = lib.seen_steps()
wide = c_int64()
many, many_len = lent(c_int64, [4] * 50)
assert call("static", many, many_len, c_int64(0), byref(wide)) == -1 and steps[0] == 1, steps[0]
assert call("static", many, many_len, c_int64(2), byref(wide)) == 0 and steps[0] == 50 and wide.value == 100
for width, height, step, room in ((4, 5, 4, 13), (7, 9, 8, 60), (16, 16, 16, 200), (3, 40, 3, 100)):
    to, to_len = lent(c_int32, [-1] * room)
    want = [-1] * room
    for y in range(height):
        for x in range(width):
            if y * step + x >= room:
                break
            want[y * step + x] = y * 100 + x
        else:
            continue
        break
    assert call("rows", to, to_len, c_size_t(width), c_size_t(height), c_size_t(step)) == -1 and list(to) == want, (width, height, list(to))
assert call("deeper", state, state_len, c_size_t(9)) == -1 and state[0] == 3 and heard[-1][1] == 3, state[0]
to, to_len = lent(c_int32, [0] * 4)
assert call("asked", to, to_len, c_int32(7), c_int32(0), byref(out)) == -1 and list(to) == [9, 0, 0, 0], list(to)
assert call("asked", to, to_len, c_int32(7), c_int32(2), byref(out)) == 0 and list(to) == [9] * 4 and out.value == 12
print("ok")
