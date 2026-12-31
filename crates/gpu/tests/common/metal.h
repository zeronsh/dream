#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <unistd.h>
#include <condition_variable>
#include <mutex>
#include <thread>
#include <type_traits>
#include <vector>

typedef unsigned uint;
typedef unsigned char uchar;
typedef unsigned short ushort;
typedef std::thread Thread;
#define thread
#define device
#define constant const
#define threadgroup static
#define kernel static
#define fragment

template <class T, int N> struct Parts;
template <class T> struct Parts<T, 2> { T x, y; };
template <class T> struct Parts<T, 3> { T x, y, z; };
template <class T> struct Parts<T, 4> { T x, y, z, w; };
template <class T, int N, size_t A> struct alignas(A) Vec : Parts<T, N> {
    Vec() {}
    template <class... P, class = std::enable_if_t<sizeof...(P) == N>> Vec(P... p) : Parts<T, N>{p...} {}
    template <size_t B> Vec(const Vec<T, N, B> &o) { memcpy((void *)this, &o, sizeof(T) * N); }
    template <size_t B> Vec(const volatile Vec<T, N, B> &o) {
        for (int k = 0; k < N; k++) ((T *)this)[k] = ((const volatile T *)&o)[k];
    }
    T operator[](uint k) const {
        if (k >= N) abort();
        return ((const T *)this)[k];
    }
};
typedef Vec<uint, 2, 8> uint2;
typedef Vec<uint, 3, 16> uint3;
typedef Vec<uint, 4, 16> uint4;
typedef Vec<float, 2, 8> float2;
typedef Vec<float, 3, 16> float3;
typedef Vec<float, 4, 16> float4;
typedef Vec<uchar, 2, 2> uchar2;
typedef Vec<uchar, 4, 4> uchar4;
typedef Vec<uint, 2, 4> packed_uint2;
typedef Vec<uint, 3, 4> packed_uint3;
typedef Vec<uint, 4, 4> packed_uint4;
typedef Vec<float, 2, 4> packed_float2;
typedef Vec<float, 3, 4> packed_float3;
typedef Vec<float, 4, 4> packed_float4;
static float4 unpack_unorm4x8_to_float(uint a) { return float4((a & 255) / 255.0f, (a >> 8 & 255) / 255.0f, (a >> 16 & 255) / 255.0f, (a >> 24) / 255.0f); }
typedef Vec<uchar, 2, 1> packed_uchar2;
typedef Vec<uchar, 4, 1> packed_uchar4;

template <class T, class F> static T as_type(F from) {
    static_assert(sizeof(T) == sizeof(F));
    T to;
    memcpy((void *)&to, &from, sizeof to);
    return to;
}
static uint made_uint(float x) { return !(x > 0) ? 0 : x >= 4294967296.0f ? 4294967295u : (uint)x; }
static uint made_uint(int x) { return x; }
static uint made_uint(uint x) { return x; }
static uint made_uint(bool x) { return x; }
struct Int {
    int own;
    operator int() const { return own; }
};
static int operator%(Int a, Int b) {
    if (a.own < 0 || b.own < 0) {
        fprintf(stderr, "ERROR: the rest of %d by %d is undefined\n", a.own, b.own);
        abort();
    }
    return a.own % b.own;
}
static int operator%(Int a, int b) { return a % Int{b}; }
static int operator%(int a, Int b) { return Int{a} % b; }
static Int made_int(float x) { return Int{x != x ? 0 : x >= 2147483648.0f ? INT32_MAX : x < -2147483648.0f ? INT32_MIN : (int)x}; }
static Int made_int(int x) { return Int{x}; }
static Int made_int(uint x) { return Int{(int)x}; }

static uint min(uint a, uint b) { return a < b ? a : b; }
static uint max(uint a, uint b) { return a > b ? a : b; }
static int min(int a, int b) { return a < b ? a : b; }
static int max(int a, int b) { return a > b ? a : b; }
static float min(float a, float b) { return fminf(a, b); }
static float max(float a, float b) { return fmaxf(a, b); }
#define abs made_abs
static uint abs(int a) { return a < 0 ? 0u - (uint)a : a; }
static float abs(float a) { return fabsf(a); }
static uint clz(uint a) { return a ? __builtin_clz(a) : 32; }
static uint ctz(uint a) { return a ? __builtin_ctz(a) : 32; }
static uint popcount(uint a) { return __builtin_popcount(a); }
static uint reverse_bits(uint a) {
    uint r = 0;
    for (int k = 0; k < 32; k++) r |= (a >> k & 1) << (31 - k);
    return r;
}
static uint rotate(uint a, uint b) { return b & 31 ? a << (b & 31) | a >> (32 - (b & 31)) : a; }
static uint addsat(uint a, uint b) { return a + b < a ? 4294967295u : a + b; }
static uint mulhi(uint a, uint b) { return (uint64_t)a * b >> 32; }
static int mulhi(int a, int b) { return (int64_t)a * b >> 32; }
static float rint(float a) { return rintf(a); }
static float floor(float a) { return floorf(a); }
static float ceil(float a) { return ceilf(a); }
static float trunc(float a) { return truncf(a); }
static float sqrt(float a) { return sqrtf(a); }
static float rsqrt(float a) { return 1 / sqrtf(a); }
namespace precise {
static float saturate(float a) { return fminf(fmaxf(a, 0), 1); }
}
static float fma(float a, float b, float c) { return fmaf(a, b, c); }

struct half {
    ushort bits;
    half() {}
    explicit half(float x) { _Float16 own = x; memcpy(&bits, &own, 2); }
    explicit operator float() const { _Float16 own; memcpy(&own, &bits, 2); return own; }
    half operator-() const { return half(-float(*this)); }
};
static half operator+(half a, half b) { return half(float(a) + float(b)); }
static half operator-(half a, half b) { return half(float(a) - float(b)); }
static half operator*(half a, half b) { return half(float(a) * float(b)); }
static half operator/(half a, half b) { return half(float(a) / float(b)); }
static half operator""h(long double x) { return half((float)x); }
static half sqrt(half a) { return half(sqrtf(float(a))); }
static half floor(half a) { return half(floorf(float(a))); }
static half ceil(half a) { return half(ceilf(float(a))); }
static half trunc(half a) { return half(truncf(float(a))); }
static half rint(half a) { return half(rintf(float(a))); }
static bool operator<(half a, half b) { return float(a) < float(b); }
static bool operator>(half a, half b) { return float(a) > float(b); }
static half min(half a, half b) { return half(fminf(float(a), float(b))); }
static half max(half a, half b) { return half(fmaxf(float(a), float(b))); }
static half abs(half a) { return half(fabsf(float(a))); }
static half saturate(half a) { return half(fminf(fmaxf(float(a), 0), 1)); }
static half fma(half a, half b, half c) { return half(float(a) * float(b) + float(c)); }

struct atomic_uint { uint v; };
enum { memory_order_relaxed };
#define CHANGES(NAME, HOW) \
    static uint NAME(volatile atomic_uint *p, uint v, int) { return HOW(&p->v, v, __ATOMIC_RELAXED); }
CHANGES(atomic_fetch_add_explicit, __atomic_fetch_add)
CHANGES(atomic_fetch_sub_explicit, __atomic_fetch_sub)
CHANGES(atomic_fetch_and_explicit, __atomic_fetch_and)
CHANGES(atomic_fetch_or_explicit, __atomic_fetch_or)
CHANGES(atomic_fetch_xor_explicit, __atomic_fetch_xor)
CHANGES(atomic_exchange_explicit, __atomic_exchange_n)
struct atomic_int { int v; };
#define CHOOSES(NAME, KIND, ROOM, HOW) \
    static KIND NAME(volatile ROOM *p, KIND v, int) { \
        KIND old = __atomic_load_n(&p->v, __ATOMIC_RELAXED); \
        while (!__atomic_compare_exchange_n(&p->v, &old, old HOW v ? old : v, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED)) {} \
        return old; \
    }
CHOOSES(atomic_fetch_min_explicit, uint, atomic_uint, <)
CHOOSES(atomic_fetch_max_explicit, uint, atomic_uint, >)
CHOOSES(atomic_fetch_min_explicit, int, atomic_int, <)
CHOOSES(atomic_fetch_max_explicit, int, atomic_int, >)
static uint atomic_load_explicit(const volatile atomic_uint *p, int) { return __atomic_load_n(&p->v, __ATOMIC_RELAXED); }
static void atomic_store_explicit(volatile atomic_uint *p, uint v, int) { __atomic_store_n(&p->v, v, __ATOMIC_RELAXED); }
static bool atomic_compare_exchange_weak_explicit(volatile atomic_uint *p, uint *e, uint v, int, int) {
    return __atomic_compare_exchange_n(&p->v, e, v, true, __ATOMIC_RELAXED, __ATOMIC_RELAXED);
}

struct Meeting {
    std::mutex lock;
    std::condition_variable woken;
    uint all = 1, here = 0, turn = 0;
    void meet() {
        std::unique_lock<std::mutex> own(lock);
        uint now = turn;
        if (++here == all) {
            here = 0;
            turn++;
            woken.notify_all();
        } else {
            woken.wait(own, [&] { return turn != now; });
        }
    }
    void leave() {
        std::unique_lock<std::mutex> own(lock);
        all--;
        if (all && here == all) {
            here = 0;
            turn++;
            woken.notify_all();
        }
    }
};
static Meeting meeting;
namespace mem_flags { enum { mem_threadgroup }; }
static void threadgroup_barrier(int) { meeting.meet(); }

struct Any {
    void *p;
    template <class T> operator T *() const { return (T *)p; }
};
struct half4 {
    float x, y, z, w;
    half4(float x, float y, float z, float w) : x(x), y(y), z(z), w(w) {}
};
static thread_local bool dropped;
static void discard_fragment() { dropped = true; }

struct Given {
    std::vector<Any> places;
    uint runs, group;
};
typedef void (*Kernel)(const Given &, uint index, uint group, uint lane);

static void take(void *to, size_t size) {
    if (size && fread(to, 1, size, stdin) != size) abort();
}
enum { MOST_SECONDS = 20 };
static void run_all(const Kernel *all, const bool *meets) {
    uint many;
    take(&many, 4);
    for (uint n = 0; n < many; n++) {
        uint head[4];
        take(head, sizeof head);
        alarm(MOST_SECONDS);
        fprintf(stderr, "\nkernel %u of ask %u\n", head[0], n);
        Given g;
        g.runs = head[1];
        g.group = head[2];
        std::vector<uint> sizes;
        for (uint k = 0; k < head[3]; k++) {
            uint size;
            take(&size, 4);
            void *p = nullptr;
            if (posix_memalign(&p, 16, size ? size : 1)) abort();
            take(p, size);
            sizes.push_back(size);
            g.places.push_back(Any{p});
        }
        Kernel own = all[head[0]];
        for (uint first = 0; first < g.runs; first += g.group) {
            if (!meets[head[0]]) {
                for (uint k = 0; k < g.group && first + k < g.runs; k++) own(g, first + k, first / g.group, k);
                continue;
            }
            meeting.all = g.group;
            std::vector<Thread> lanes;
            for (uint k = 0; k < g.group; k++) lanes.emplace_back([&, k] {
                own(g, first + k, first / g.group, k);
                meeting.leave();
            });
            for (auto &l : lanes) l.join();
        }
        for (uint k = 0; k < sizes.size(); k++) {
            fwrite(g.places[k].p, 1, sizes[k], stdout);
            free(g.places[k].p);
        }
        fflush(stdout);
    }
}
