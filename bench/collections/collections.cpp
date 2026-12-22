#include <algorithm>
#include <chrono>
#include <climits>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <functional>
#include <map>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Clock = chrono::steady_clock;
typedef uint64_t u64;

struct Report {
    vector<long> best;
    size_t at = 0;
    u64 sink = 0;
    bool done = false;
};

template <class P, class R> void measure(Report &r, const char *name, size_t n, P prepare, R run) {
    size_t batch = max<size_t>(1, 2048 / n);
    vector<decltype(prepare())> states;
    states.reserve(batch);
    for (size_t i = 0; i < batch; i++) states.push_back(prepare());
    auto start = Clock::now();
    for (auto &s : states) r.sink ^= run(s);
    long took = chrono::nanoseconds(Clock::now() - start).count();
    if (r.at == r.best.size()) r.best.push_back(took);
    r.best[r.at] = min(r.best[r.at], took);
    if (r.done) printf("%s %zu %.3f\n", name, n, double(r.best[r.at]) / double(batch * n));
    r.at++;
}

template <class C> u64 group(const string &filter, const char *name, size_t n, C cases) {
    if (string(name).find(filter) == string::npos) return 0;
    Report r;
    auto start = Clock::now();
    int rounds = 0;
    while (!r.done) {
        rounds++;
        r.done = rounds >= 3 && chrono::milliseconds(700) <= Clock::now() - start;
        r.at = 0;
        cases(r, n);
    }
    return r.sink;
}

u64 mixed(u64 &state) {
    u64 z = state += 0x9e3779b97f4a7c15;
    z = (z ^ z >> 30) * 0xbf58476d1ce4e5b9;
    z = (z ^ z >> 27) * 0x94d049bb133111eb;
    return z ^ z >> 31;
}
vector<u64> integers(size_t n) {
    u64 state = 1;
    vector<u64> v(n);
    for (auto &x : v) x = mixed(state);
    return v;
}
vector<string> words(size_t n) {
    u64 state = 1;
    vector<string> v(n);
    for (auto &w : v) w = "key" + to_string(mixed(state) >> 24);
    return v;
}
vector<pair<u64, u64>> pairs(size_t n) {
    vector<pair<u64, u64>> v;
    for (u64 x : integers(n)) v.push_back({x % 1024, x});
    return v;
}
unordered_map<u64, u64> number_map(size_t n) {
    unordered_map<u64, u64> m;
    for (u64 x : integers(n)) m[x] = x;
    return m;
}
map<u64, u64> number_tree(size_t n) {
    map<u64, u64> m;
    for (u64 x : integers(n)) m[x] = x;
    return m;
}

void vectors(Report &r, size_t n) {
    measure(r, "vec.push", n, [] { return 0; }, [&](int) { vector<u64> v; for (size_t i = 0; i < n; i++) v.push_back(i); return v[n - 1]; });
    measure(r, "vec.sum", n, [&] { return integers(n); }, [](auto &v) { u64 sum = 0; for (u64 x : v) sum += x; return sum; });
    measure(r, "vec.retain", n, [&] { return integers(n); }, [](auto &v) { erase_if(v, [](u64 x) { return x & 1; }); return v.size(); });
}
void sorting(Report &r, size_t n) {
    auto stable = [&](auto &v) { stable_sort(v.begin(), v.end()); return v[n / 2]; };
    auto mapped = [&](auto f) { return [=] { vector<u64> v; for (u64 i = 0; i < n; i++) v.push_back(f(i)); return v; }; };
    measure(r, "sort.u64", n, [&] { return integers(n); }, stable);
    measure(r, "sort.u32", n, [&] { auto v = integers(n); return vector<uint32_t>(v.begin(), v.end()); }, stable);
    measure(r, "sort.few", n, [&] { auto v = integers(n); for (auto &x : v) x %= 16; return v; }, stable);
    measure(r, "sort.ascending", n, mapped([](u64 i) { return i; }), stable);
    measure(r, "sort.descending", n, mapped([=](u64 i) { return n - i; }), stable);
    measure(r, "sort.runs", n, mapped([=](u64 i) { return i * 16 % n; }), stable);
    measure(r, "sort.pair", n, [&] { return pairs(n); }, [&](auto &v) { stable_sort(v.begin(), v.end()); return v[n / 2].second; });
    measure(r, "sort.string", n, [&] { return words(n); }, [&](auto &v) { stable_sort(v.begin(), v.end()); return v[n / 2].size(); });
    measure(r, "unstable.u64", n, [&] { return integers(n); }, [&](auto &v) { sort(v.begin(), v.end()); return v[n / 2]; });
    measure(r, "unstable.pair", n, [&] { return pairs(n); }, [&](auto &v) { sort(v.begin(), v.end()); return v[n / 2].second; });
    measure(r, "unstable.string", n, [&] { return words(n); }, [&](auto &v) { sort(v.begin(), v.end()); return v[n / 2].size(); });
    measure(r, "select.u64", n, [&] { return integers(n); }, [&](auto &v) { nth_element(v.begin(), v.begin() + n / 2, v.end()); return v[n / 2]; });
    measure(r, "search.u64", n, [&] { auto v = integers(n); sort(v.begin(), v.end()); return pair{v, integers(n)}; }, [](auto &p) {
        u64 sum = 0;
        for (u64 x : p.second) sum += lower_bound(p.first.begin(), p.first.end(), x) - p.first.begin();
        return sum;
    });
}
void maps(Report &r, size_t n) {
    measure(r, "map.insert", n, [&] { return integers(n); }, [](auto &v) { auto &m = *new unordered_map<u64, u64>; for (u64 x : v) m[x] = x; return m.size(); });
    auto look = [](u64 offset) { return [=](auto &p) { u64 sum = 0; for (u64 x : p.second) { auto i = p.first.find(x + offset); if (i != p.first.end()) sum += i->second; } return sum; }; };
    measure(r, "map.hit", n, [&] { return pair{number_map(n), integers(n)}; }, look(0));
    measure(r, "map.miss", n, [&] { return pair{number_map(n), integers(n)}; }, look(1));
    measure(r, "map.iterate", n, [&] { return number_map(n); }, [](auto &m) { u64 sum = 0; for (auto &[k, v] : m) sum += k ^ v << 1; return sum; });
    measure(r, "map.remove", n, [&] { return pair{number_map(n), integers(n)}; }, [](auto &p) { u64 sum = 0; for (u64 x : p.second) sum += p.first.erase(x); return sum; });
}
void trees(Report &r, size_t n) {
    measure(r, "btree.insert", n, [&] { return integers(n); }, [](auto &v) { auto &m = *new map<u64, u64>; for (u64 x : v) m[x] = x; return m.size(); });
    measure(r, "btree.append", n, [] { return 0; }, [&](int) { auto &m = *new map<u64, u64>; for (u64 x = 0; x < n; x++) m[x] = x; return m.size(); });
    measure(r, "btree.get", n, [&] { return pair{number_tree(n), integers(n)}; }, [](auto &p) { u64 sum = 0; for (u64 x : p.second) sum += p.first.find(x)->second; return sum; });
    measure(r, "btree.iterate", n, [&] { return number_tree(n); }, [](auto &m) { u64 sum = 0; for (auto &[k, v] : m) sum += k ^ v << 1; return sum; });
    measure(r, "btree.remove", n, [&] { return pair{number_tree(n), integers(n)}; }, [](auto &p) { u64 sum = 0; for (u64 x : p.second) sum += p.first.erase(x); return sum; });
}
void queues(Report &r, size_t n) {
    typedef priority_queue<u64, vector<u64>, greater<u64>> Heap;
    measure(r, "heap.push", n, [&] { return integers(n); }, [](auto &v) { Heap h; for (u64 x : v) h.push(x); return h.top(); });
    measure(r, "heap.pop", n, [&] { auto v = integers(n); return Heap(greater<u64>(), v); }, [](auto &h) { u64 sum = 0; while (!h.empty()) { sum = sum * 3 + h.top(); h.pop(); } return sum; });
    auto queue = [&] { auto v = integers(n); return deque<u64>(v.begin(), v.end()); };
    measure(r, "deque.cycle", n, queue, [&](auto &d) { u64 sum = 0; for (size_t i = 0; i < n; i++) { u64 x = d.front(); d.pop_front(); sum += x; d.push_back(x ^ sum); } return sum; });
    measure(r, "deque.iterate", n, queue, [](auto &d) { u64 sum = 0; for (u64 x : d) sum += x; return sum; });
}

int main(int argc, char **argv) {
    string filter = argc > 1 ? argv[1] : "";
    u64 sink = 0;
    for (size_t n : {16, 1000, 30000, 1000000}) {
        sink ^= group(filter, "vectors", n, vectors);
        sink ^= group(filter, "sorting", n, sorting);
        sink ^= group(filter, "maps", n, maps);
        sink ^= group(filter, "trees", n, trees);
        sink ^= group(filter, "queues", n, queues);
    }
    printf("sink %d\n", sink != 1);
}
