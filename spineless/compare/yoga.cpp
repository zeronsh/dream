#include <yoga/Yoga.h>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <thread>
#include <pthread.h>
#include <unistd.h>
using N = YGNodeRef;
static YGConfigRef cfg;
static N fresh() { N n = YGNodeNewWithConfig(cfg); YGNodeStyleSetAlignItems(n, YGAlignFlexStart); YGNodeStyleSetFlexShrink(n, 0); return n; }
static N line(YGFlexDirection d) { N n = fresh(); YGNodeStyleSetFlexDirection(n, d); YGNodeStyleSetGap(n, YGGutterAll, 1); return n; }
static void size(N n, float w, float h) { YGNodeStyleSetWidth(n, w); YGNodeStyleSetHeight(n, h); }
static N block(float w, float h) { N n = fresh(); size(n, w, h); return n; }
static void add(N p, N k) { YGNodeInsertChild(p, k, YGNodeGetChildCount(p)); }
struct Tree { N root, list, leaf; std::vector<N> all; float w = 1000; void lay() { YGNodeCalculateLayout(root, w, 1000, YGDirectionLTR); } };
static Tree build(const char* shape, size_t n) {
  Tree t; t.root = fresh(); YGNodeStyleSetFlexDirection(t.root, YGFlexDirectionColumn); size(t.root, 1000, 1000);
  if (!strcmp(shape, "wide")) {
    t.list = line(YGFlexDirectionRow); add(t.root, t.list);
    for (size_t i = 0; i < n; i++) { N k = block(16, 10); add(t.list, k); t.all.push_back(k); }
    t.leaf = t.all[n / 2];
  } else if (!strcmp(shape, "deep")) {
    N at = line(YGFlexDirectionRow); add(t.root, at);
    for (size_t i = 1; i < n; i++) { N k = line(YGFlexDirectionRow); add(at, k); at = k; }
    t.leaf = block(10, 10); add(at, t.leaf); t.list = at; t.all.push_back(t.leaf);
  } else if (!strcmp(shape, "bushy")) {
    std::vector<N> q; q.push_back(line(YGFlexDirectionRow)); add(t.root, q[0]); size_t k = 0;
    while (q.size() < n) { for (int i = 0; i < 8; i++) { N s = line(k % 2 == 0 ? YGFlexDirectionColumn : YGFlexDirectionRow); add(q[k], s); q.push_back(s); } k++; }
    for (size_t i = k; i < q.size(); i++) { size(q[i], 10, 10); t.all.push_back(q[i]); }
    t.leaf = q.back(); t.list = YGNodeGetParent(t.leaf);
  } else {
    for (size_t j = 0; j < (n / 10 ? n / 10 : 1); j++) {
      N l = fresh(); YGNodeStyleSetFlexDirection(l, YGFlexDirectionRow); YGNodeStyleSetAlignSelf(l, YGAlignStretch); add(t.root, l);
      for (int i = 0; i < 9; i++) { N k; if (i == 1) { k = fresh(); YGNodeStyleSetFlexGrow(k, 1); YGNodeStyleSetHeight(k, 20); } else { k = block(16, 10); t.all.push_back(k); } add(l, k); }
    }
    t.list = t.root; t.leaf = t.all[t.all.size() / 2];
  }
  return t;
}
static size_t rss() { FILE* f = fopen("/proc/self/statm", "r"); size_t a, b; if (fscanf(f, "%zu %zu", &a, &b) != 2) b = 0; fclose(f); return b * 4096; }
static double now() { return std::chrono::duration<double, std::nano>(std::chrono::steady_clock::now().time_since_epoch()).count(); }
static char** A;
static void* work(void*) {
  const char *op = A[1], *shape = A[2]; size_t n = strtoul(A[3], 0, 10), times = strtoul(A[4], 0, 10);
  cfg = YGConfigNew(); YGConfigSetPointScaleFactor(cfg, 0);
  if (!strcmp(op, "build") || !strcmp(op, "first") || !strcmp(op, "memory")) {
    double spent = 0;
    for (size_t i = 0; i < times; i++) {
      size_t had = rss(); double from = now(); Tree t = build(shape, n); double built = now(); t.lay(); double end = now();
      spent += end - (!strcmp(op, "first") ? built : from);
      if (!strcmp(op, "memory")) { printf("%f 0\n", double(rss() - had) / n); return 0; }
      YGNodeFreeRecursive(t.root);
    }
    printf("%f 0\n", times ? spent / times : 0); return 0;
  }
  Tree t = build(shape, n); t.lay(); double from = now();
  for (size_t i = 0; i < times; i++) {
    float big = i % 2 ? 16 : 20;
    if (!strcmp(op, "style")) { size(t.leaf, big, 10); t.lay(); }
    else if (!strcmp(op, "same")) { size(t.leaf, 16, 10); t.lay(); }
    else if (!strcmp(op, "nothing")) t.lay();
    else if (!strcmp(op, "some")) { for (size_t k = 0; k < t.all.size(); k += 100) size(t.all[k], big, 10); t.lay(); }
    else if (!strcmp(op, "add")) { N s = block(16, 10); YGNodeInsertChild(t.list, s, 0); t.lay(); YGNodeRemoveChild(t.list, s); YGNodeFree(s); t.lay(); }
    else if (!strcmp(op, "resize")) { t.w = big * 40; size(t.root, big * 40, big * 40); t.lay(); }
  }
  double spent = now() - from;
  printf("%f %f\n", times ? spent / times : 0, YGNodeLayoutGetWidth(t.leaf) + YGNodeLayoutGetLeft(t.leaf)); return 0;
}
int main(int c, char** v) { A = v; pthread_attr_t a; pthread_attr_init(&a); pthread_attr_setstacksize(&a, size_t(12) << 30); pthread_t p; if (pthread_create(&p, &a, work, 0)) return 1; pthread_join(p, 0); }
