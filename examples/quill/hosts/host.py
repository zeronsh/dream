import ctypes, sys, time
from ctypes import CFUNCTYPE, POINTER, Structure, byref, c_char_p, c_double, c_int32, c_size_t, c_uint32, c_void_p

lib = ctypes.CDLL(sys.argv[1])
Call = CFUNCTYPE(c_double, POINTER(c_double), c_size_t, c_void_p)

class HostCall(Structure):
    _fields_ = [("call", Call), ("user", c_void_p)]

def declared(name, result, *given):
    f = getattr(lib, name)
    f.restype, f.argtypes = result, given
    return f

new = declared("quill_new", c_void_p)
free = declared("quill_free", None, c_void_p)
load = declared("quill_load", c_int32, c_void_p, c_char_p, c_size_t)
show = declared("quill_show", c_int32, c_void_p, c_char_p, c_size_t, POINTER(c_void_p), POINTER(c_size_t))
call = declared("quill_call", c_int32, c_void_p, c_char_p, c_size_t, POINTER(c_double), c_size_t, POINTER(c_double))
define = declared("quill_define", None, c_void_p, c_char_p, c_size_t, c_uint32, HostCall)
problem = declared("quill_problem", c_void_p, c_void_p, POINTER(c_size_t))

class Quill:
    def __init__(self):
        self.at, self.kept = new(), []
    def __del__(self):
        free(self.at)
    def check(self, code):
        if code:
            size = c_size_t()
            raise ValueError(ctypes.string_at(problem(self.at, byref(size)), size.value).decode() if code > 0 else "given up")
    def define(self, name, takes, f):
        back = Call(lambda given, count, _: f(*given[:count]))
        self.kept.append(back)
        define(self.at, name.encode(), len(name.encode()), takes, HostCall(back, None))
    def load(self, text):
        text = text.encode()
        self.check(load(self.at, text, len(text)))
    def show(self, text):
        text, at, size = text.encode(), c_void_p(), c_size_t()
        self.check(show(self.at, text, len(text), byref(at), byref(size)))
        return ctypes.string_at(at, size.value).decode()
    def call(self, name, *given):
        name, answer = name.encode(), c_double()
        self.check(call(self.at, name, len(name), (c_double * len(given))(*given), len(given), byref(answer)))
        return answer.value

q = Quill()
q.define("round", 1, lambda x: float(int(x + 0.5)))
q.load(open(sys.argv[2]).read())
assert q.call("fib", 20) == 6765 and q.call("area", 2.5, 1.7) == 4.3 and q.show('greeting + " Zoë"') == "hello Zoë"
try:
    q.load("1 +")
    raise SystemExit("not refused")
except ValueError as e:
    assert str(e) == "line 1: the text ends too early"
q.load("fn one() { 1 }")
begun = time.perf_counter()
for _ in range(100000):
    q.call("one")
print(f"Python: a call {(time.perf_counter() - begun) * 1e4:.0f} ns", file=sys.stderr)
print("ok")
