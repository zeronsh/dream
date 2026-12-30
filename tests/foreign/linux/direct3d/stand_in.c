#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <unistd.h>
typedef uint64_t u64; typedef uint32_t u32; typedef size_t N;
enum { DEVICE, QUEUE, ALLOCATOR, LIST, FENCE, HEAP, RESOURCE, ROOT, PIPE, BLOB, FACTORY, ADAPTER, SIGNATURE, CHAIN, HANDLE, KINDS };
enum { VALUES = 2, TYPED = 3, RAW = 4, ROWS = 5, W_TYPED = 6, W_RAW = 7, W_ROWS = 8 };
enum { FOR_TARGET = 4, FOR_WORK = 8, DEEP_WRITES = 16, DEEP_READS = 32, SEEN = 0xc0, TOLD = 0x200, INTO = 0x400, OUT_OF = 0x800 };
typedef struct Obj Obj;
typedef struct { Obj *thing; u64 plan; int kind; int gap; } Seat;
typedef struct { int kind; u32 a, b, count; u32 first, many, space, at; int is_write; } Param;
typedef struct { int kind; u32 space, first, last; } Need;
typedef struct { Obj *thing; Seat *seat; u64 from, len, hash; int reg; bool writes, tells, is_copied, is_seat; } Use;
typedef struct Order { int what; Obj *a, *b; u64 n[8]; u64 key, words; Use use[40]; int uses; Obj *into[9]; struct Order *next; } Order;
struct Obj {
  void **run; long refs; int kind; bool is_closed, is_buffer, is_deep; int home;
  uint8_t *at; N len; u32 w, h; int state, rest; bool is_taken, was_written; u64 now;
  u64 key; Param params[64]; int count; Need needs[2][64]; int need[2]; Obj *root;
  Order *first, **last; Obj **held; N holds, room; Obj *from; int waits;
  Obj *work_root, *draw_root, *pipe; u64 place[2][64]; u32 words[2][64][20]; bool has[2][64]; Obj *into[9]; u64 look[4]; u64 mesh[4], more[4];
  u64 done;
};
typedef struct Sent { Obj *shown; Order *first; Obj **held; N holds; Obj *from; u64 fence; bool is_list, starts; Obj *list; struct Sent *next; } Sent;
static Sent *sent, **last_sent = &sent; static Obj *all[1 << 16]; static N everything; static Obj *the_fence; static void *tables[KINDS][64];
#define FAIL(...) do { fprintf(stderr, "direct3d: " __VA_ARGS__); fputc('\n', stderr); abort(); } while (0)
static u64 mix(u64 h, u64 v) { h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdull; return h ^ h >> 32; }
static u64 words(const void *from, N len) { const uint8_t *p = from; u64 h = 7; for (N i = 0; i + 4 <= len; i += 4) { u32 w; memcpy(&w, p + i, 4); if (w) h = mix(mix(h, i), w); } return h; }
static long alive[KINDS];
__attribute__((destructor)) static void all_is_given_back(void) { for (int i = 0; i < KINDS; i++) if (alive[i]) { fprintf(stderr, "direct3d: %ld things of kind %d are never given back\n", alive[i], i); fflush(NULL); _exit(3); } }
static Obj *obj(int kind) { alive[kind]++; Obj *o = calloc(1, sizeof *o); o->run = tables[kind]; o->refs = 1; o->kind = kind; o->last = &o->first; return o; }
static Obj *lies_at(u64 at) { for (N i = everything; i-- > 0;) if (at >= (u64)all[i]->at && at < (u64)all[i]->at + all[i]->len) return all[i]; FAIL("nothing lies at %lx", (long)at); }
static u32 drop(Obj *o) {
  if (--o->refs > 0) return (u32)o->refs;
  if (o->kind == CHAIN) for (int i = 0; i < 3; i++) if (o->into[i]) { if (o->into[i]->refs != 1) FAIL("a window is closed while a picture of it is held"); drop(o->into[i]); }
  if (o->waits) FAIL("a thing of kind %d is dropped while the card uses it", o->kind);
  if (o->kind == RESOURCE && o->at) { for (N i = 0; i < everything; i++) if (all[i] == o) { all[i] = all[--everything]; break; } memset(o->at, 0xdd, o->len); free(o->at); }
  if (o->kind == HEAP) free(o->at);
  alive[o->kind]--; o->run = NULL; free(o); return 0;
}
static void hold(Obj *list, Obj *o) { if (!o) return; for (N i = list->holds; i-- > 0;) if (list->held[i] == o) return; if (list->holds == list->room) { list->room = list->room * 2 + 16; list->held = realloc(list->held, list->room * sizeof *list->held); } o->waits++; list->held[list->holds++] = o; }
static bool is_free(const uint8_t *p) { for (int i = 0; i < 16; i++) if (p[i] != 0xdd) return false; return true; }
static u64 length_of(Obj *o, u64 from) { u64 end = from; while (end + 16 <= o->len && !is_free(o->at + end)) end += 16; return end - from; }
static void needs(Obj *o, int state, bool writes) {
  if (o->state == 0 && (o->is_buffer || !writes)) { o->state = state; o->is_taken = true; return; }
  if (o->is_taken && !writes && o->state != FOR_WORK && o->state != INTO) { o->state |= state; return; }
  if (writes ? o->state != state : !(o->state & state)) FAIL("a resource is in state %x and is used as %x", o->state, state);
}
static u64 taken(Order *o) {
  u64 h = o->words ? mix(o->key, o->words) : o->key;
  for (int i = 0; i < o->uses; i++) {
    Use *u = &o->use[i]; Obj *t = u->thing;
    if (u->is_seat && (u->seat->thing != t || u->seat->plan != u->hash)) FAIL("a view was written anew while the card reads it");
    if (!t) { h = mix(h, u->reg); continue; }
    if (u->tells) continue;
    if (u->is_copied) { u64 now = words(t->at + u->from, u->len); if (now != u->hash) FAIL("what a list was given was written anew while the card reads it"); h = mix(mix(mix(h, u->reg), u->len), now); continue; }
    if (u->writes) { needs(t, FOR_WORK, true); if (t->was_written) FAIL("two runs write one resource without a barrier"); }
    else needs(t, SEEN, false);
    for (int k = 0; k < 9; k++) if (t == o->into[k]) FAIL("a texture is read and drawn into");
    h = mix(mix(h, u->reg), t->is_buffer ? words(t->at + u->from, t->len - u->from) : t->now); if (u->is_seat) h = mix(h, u->hash);
  }
  return h;
}
static void keep(uint8_t *at, u64 v, N room) { memcpy(at, &v, room < 8 ? room : 8); }
static bool is_blank(Obj *o) { for (N i = 0; i < o->len; i++) if (o->at[i]) return false; return true; }
static Obj *to_wipe[4096]; static N wipes;
static void wipe_at_the_end(Obj *o) { for (N i = 0; i < wipes; i++) if (to_wipe[i] == o) return; if (wipes == 4096) FAIL("too much to wipe"); o->refs++; to_wipe[wipes++] = o; }
static void wipe_later(Order *o) { if ((o->what == 4 || o->what == 5) && o->b->is_buffer && o->b->home == 2 && !is_blank(o->b)) wipe_at_the_end(o->b); for (int i = 0; i < o->uses; i++) if (o->use[i].is_copied) wipe_at_the_end(o->use[i].thing); }
static void run(Order *o) {
  if (o->what == 1) {
    Obj *t = o->a; if (o->n[0] == 2) { if (!t) { for (N i = 0; i < everything; i++) all[i]->was_written = false; return; } if (t->state != FOR_WORK) FAIL("a barrier between runs in state %x", t->state); t->was_written = false; return; }
    if (t->state != (int)o->n[1] && !(t->is_buffer && t->state == 0)) FAIL("a barrier from %x, the state is %x", (int)o->n[1], t->state);
    t->state = (int)o->n[2]; t->is_taken = false; t->was_written = false;
  } else if (o->what == 2) {
    u64 h = mix(mix(mix(taken(o), o->n[0]), o->n[1]), o->n[2]);
    for (int i = 0; i < o->uses; i++) { Use *u = &o->use[i]; if (!u->writes || u->tells || !u->thing) continue; u64 v = mix(h, u->reg); if (u->thing->is_buffer) keep(u->thing->at + u->from, v, u->thing->len - u->from); else u->thing->now = v; u->thing->was_written = true; }
  } else if (o->what == 3) {
    u64 h = taken(o); for (int i = 0; i < 8; i++) h = mix(h, o->n[i]);
    if (o->a) { needs(o->a, TOLD, false); h = mix(h, words(o->a->at + o->n[6], 20)); }
    for (int i = 0; i < 9; i++) if (o->into[i]) { needs(o->into[i], i == 8 ? DEEP_WRITES : FOR_TARGET, true); o->into[i]->now = mix(o->into[i]->now, mix(h, i)); }
  } else if (o->what == 4) { needs(o->a, INTO, true); if (o->b->home == 1) needs(o->b, OUT_OF, false); memmove(o->a->at + o->n[0], o->b->at + o->n[1], o->n[2]); }
  else if (o->what == 5) {
    if (o->a->is_buffer) { needs(o->b, OUT_OF, false); for (N y = 0; y < o->n[2]; y++) for (N x = 0; x + 4 <= o->n[4]; x += 4) { u32 v = (u32)mix(o->b->now, y * 65536 + x); memcpy(o->a->at + o->n[0] + y * o->n[3] + x, &v, 4); } }
    else { needs(o->a, INTO, true); u64 h = o->b->is_buffer ? 5 : o->b->now; if (o->b->is_buffer) for (N y = 0; y < o->n[2]; y++) h = mix(h, words(o->b->at + o->n[0] + y * o->n[3], o->n[4])); else needs(o->b, OUT_OF, false); bool whole = o->n[1] == o->a->w && o->n[2] == o->a->h; h = mix(h, o->n[5]); o->a->now = whole ? h : mix(o->a->now, h); }
  } else if (o->what == 6) { needs(o->a, o->n[4] ? DEEP_WRITES : FOR_TARGET, true); o->a->now = mix(mix(mix(mix(11, o->n[0]), o->n[1]), o->n[2]), o->n[3]); }
}
static void tells_in_its_own_place(Order *first) {
  u64 whose[512] = { 0 }, seen[512]; N count = 0, last = 0;
  for (Order *o = first; o; o = o->next) if (o->what == 3) return;
  for (Order *o = first; o; o = o->next) for (int i = 0; i < o->uses; i++) if (o->use[i].tells) {
    N k = o->use[i].from / 4 % 512; if (whose[k] && whose[k] != o->key) FAIL("two kernels tell at %zu", k);
    whose[k] = o->key; if (k > last) last = k; N n = 0; while (n < count && seen[n] != o->key) n++; if (n == count && count < 512) seen[count++] = o->key;
  }
  if (count && last >= count) FAIL("a kernel tells at %zu of %zu", last, count);
}
static void run_first(void) {
  Sent *s = sent; sent = s->next; if (!sent) last_sent = &sent;
  if (s->shown) { if (s->shown->state != 0) FAIL("a picture is shown in state %x", s->shown->state); s->shown->waits--; }
  else if (s->is_list) {
    if (s->starts) for (N i = 0; i < everything; i++) if (all[i]->home == 1) { all[i]->state = 0; all[i]->is_taken = all[i]->was_written = false; }
    tells_in_its_own_place(s->first);
    for (Order *o = s->first; o; o = o->next) run(o);
    for (Order *o = s->first; o; o = o->next) wipe_later(o);
    for (Order *o = s->first; o;) { Order *n = o->next; free(o); o = n; }
    for (N i = 0; i < s->holds; i++) { Obj *o = s->held[i]; if (!o->is_buffer && o->is_taken) { o->state = 0; o->is_taken = false; } if (--o->waits < 0) FAIL("held too seldom"); }
    free(s->held); s->from->waits--;
  } else { for (N i = 0; i < wipes; i++) { memset(to_wipe[i]->at, 0xdd, to_wipe[i]->len); drop(to_wipe[i]); } wipes = 0; the_fence->done = s->fence; }
  free(s);
}
static u32 F_refs(Obj *o) { return (u32)++o->refs; }
static int asks(Obj *o, void *id, void **into) { if (o->kind == CHAIN) { o->refs++; *into = o; return 0; } *into = NULL; return -1; }
static int d_queue(Obj *d, void *p, void *id, Obj **o) { *o = obj(QUEUE); return 0; }
static int d_allocator(Obj *d, int kind, void *id, Obj **o) { *o = obj(ALLOCATOR); return 0; }
static void find(Obj *o, int side, const uint8_t *code, N bytes) {
  u32 parts; if (!code || !bytes) return; if (memcmp(code, "DXBC", 4)) FAIL("this is no shader"); memcpy(&parts, code + 28, 4); o->key = mix(o->key, words(code, bytes));
  for (u32 i = 0; i < parts; i++) {
    u32 at, info, count, each; memcpy(&at, code + 32 + 4 * i, 4); if (memcmp(code + at, "PSV0", 4)) continue;
    const uint8_t *p = code + at + 8; memcpy(&info, p, 4); p += 4 + info; memcpy(&count, p, 4); p += 4; if (!count) return; memcpy(&each, p, 4); p += 4;
    for (u32 k = 0; k < count; k++, p += each) { u32 w[4]; memcpy(w, p, 16); if (w[0] == 1) continue; o->needs[side][o->need[side]++] = (Need){ (int)w[0], w[1], w[2], w[3] }; }
    return;
  }
  FAIL("a shader without PSV0");
}
typedef struct { const uint8_t *at; N bytes; } Code;
typedef struct { Obj *root; Code vertex, pixel; u64 unused[6], outputs[4]; uint8_t looks[428]; u64 inputs; u32 input_count, gap, more[14]; } Drawing;
typedef struct { Obj *root; Code code; } Working;
static void passed(Code c) { FILE *f = c.bytes && getenv("SHOWS_WHAT_IS_PASSED") ? fopen("passed", "ab") : NULL; if (f) { fwrite(c.at, 1, c.bytes, f); fclose(f); } }
static int d_drawn(Obj *d, Drawing *p, void *id, Obj **o) { Obj *m = obj(PIPE); m->root = p->root; m->key = mix(words(p->looks, 428), words(p->more, 56)); find(m, 0, p->vertex.at, p->vertex.bytes); find(m, 1, p->pixel.at, p->pixel.bytes); passed(p->pixel); *o = m; return 0; }
static int d_worked(Obj *d, Working *p, void *id, Obj **o) { Obj *m = obj(PIPE); m->root = p->root; find(m, 0, p->code.at, p->code.bytes); *o = m; return 0; }
static int d_list(Obj *d, u32 node, int kind, Obj *from, void *state, void *id, Obj **o) { *o = obj(LIST); (*o)->from = from; return 0; }
static int d_supports(Obj *d, int what, void *into, u32 bytes) { return -1; }
static int d_heap(Obj *d, u32 *p, void *id, Obj **o) { *o = obj(HEAP); (*o)->at = calloc(p[1], sizeof(Seat)); (*o)->len = p[1]; return 0; }
static u32 d_step(Obj *d, int kind) { return sizeof(Seat); }
static int d_root(Obj *d, u32 node, Obj *from, N bytes, void *id, Obj **o) { *o = obj(ROOT); memcpy((*o)->params, from->params, sizeof from->params); (*o)->count = from->count; return 0; }
static void seat(Seat *s, Obj *o, const void *plan, N bytes, int kind) { s->thing = o; s->plan = mix(kind, plan ? words(plan, bytes) : 0); s->kind = kind; }
static void d_srv(Obj *d, Obj *o, void *p, Seat *s) { seat(s, o, p, 36, 1); }
static void d_uav(Obj *d, Obj *o, void *c, void *p, Seat *s) { seat(s, o, p, 40, 2); }
static void d_rtv(Obj *d, Obj *o, void *p, Seat *s) { seat(s, o, p, 0, 3); }
static void d_dsv(Obj *d, Obj *o, void *p, Seat *s) { seat(s, o, p, 24, 4); }
typedef struct { int kind; u64 alignment, width; u32 height; uint16_t depth, levels; int format; u32 samples, quality; int order, flags; } Plan;
static int d_resource(Obj *d, int *memory, int flags, Plan *p, int state, void *clear, void *id, Obj **into) {
  Obj *o = obj(RESOURCE); o->home = memory[0] == 1 ? 1 : 2; o->is_buffer = p->kind == 1; o->w = (u32)p->width; o->h = p->height; o->rest = o->state = o->is_buffer && o->home == 1 ? 0 : state; o->now = 0xbad;
  if (o->is_buffer) { if (everything == 1 << 16) FAIL("too many buffers"); o->len = p->width; o->at = aligned_alloc(65536, (o->len + 65535) & ~65535ull); memset(o->at, memory[0] == 2 ? 0xdd : 0, o->len); all[everything++] = o; }
  *into = o; return 0;
}
static int d_fence(Obj *d, u64 first, int flags, void *id, Obj **o) { *o = the_fence = obj(FENCE); return 0; }
static int d_gone(Obj *d) { return 0; }
static int d_signature(Obj *d, void *p, void *root, void *id, Obj **o) { *o = obj(SIGNATURE); return 0; }
static void put_sent(Sent s) { Sent *n = malloc(sizeof *n); *n = s; n->next = NULL; *last_sent = n; last_sent = &n->next; }
static void q_lists(Obj *q, u32 count, Obj **lists) {
  for (u32 i = 0; i < count; i++) { Obj *l = lists[i]; if (!l->is_closed) FAIL("a list is sent that is not closed"); l->from->waits++; put_sent((Sent){ .first = l->first, .held = l->held, .holds = l->holds, .from = l->from, .is_list = true, .starts = i == 0 }); l->first = NULL; l->last = &l->first; l->held = NULL; l->holds = l->room = 0; }
}
static int q_signal(Obj *q, Obj *f, u64 value) { put_sent((Sent){ .fence = value }); return 0; }
static int a_reset(Obj *a) { if (a->waits) FAIL("memory of commands is used again while the card reads them"); return 0; }
static u64 f_value(Obj *f) { if (sent && ++f->count % 5 == 0) run_first(); return f->done; }
static int f_event(Obj *f, u64 value, void *event) { while (f->done < value) { if (!sent) FAIL("waits forever"); run_first(); } return 0; }
static void h_first(Obj *h, u64 *into) { *into = (u64)h->at; }
static int r_map(Obj *r, u32 part, void *range, void **into) { if (r->home == 1) FAIL("memory of the card is mapped"); *into = r->at; return 0; }
static u64 r_place(Obj *r) { return (u64)r->at; }
static int l_close(Obj *l) { l->is_closed = true; return 0; }
static int l_reset(Obj *l, Obj *a, Obj *pipe) {
  if (!l->is_closed) FAIL("a list is begun twice"); if (a->waits) FAIL("a list is begun in memory that is read"); if (l->first) FAIL("a list was never sent");
  l->is_closed = false; l->from = a; l->work_root = l->draw_root = l->pipe = NULL; memset(l->has, 0, sizeof l->has); memset(l->into, 0, sizeof l->into); memset(l->look, 0, sizeof l->look); memset(l->mesh, 0, sizeof l->mesh); memset(l->more, 0, sizeof l->more); return 0;
}
static Order *order(Obj *l, int what) { if (l->is_closed) FAIL("a closed list is written"); Order *o = calloc(1, sizeof *o); o->what = what; *l->last = o; l->last = &o->next; return o; }
static void uses(Obj *l, Order *o, int side, int stage, Obj *root) {
  Obj *p = l->pipe;
  for (int i = 0; i < p->need[stage]; i++) for (u32 reg = p->needs[stage][i].first; reg <= p->needs[stage][i].last; reg++) {
    Need n = p->needs[stage][i]; int k = 0; bool writes = n.kind >= W_TYPED;
    for (; k < root->count; k++) {
      Param *r = &root->params[k];
      if (r->kind == 0 ? (n.kind != VALUES && r->is_write == writes && r->space == n.space && reg >= r->first && reg < r->first + r->many) : (r->a == reg && r->b == n.space && (r->kind == 3 ? n.kind >= TYPED && !writes : r->kind == 4 ? writes : n.kind == VALUES))) break;
    }
    if (k == root->count) FAIL("no place for %d of kind %d", reg, n.kind);
    if (!l->has[side][k]) FAIL("nothing is given at %d, where a shader takes kind %d", k, n.kind);
    Param *r = &root->params[k]; Use *u = &o->use[o->uses++]; u->reg = (int)(k * 100 + reg + (writes ? 50 : 0)); u->writes = writes; if (o->uses > 40) FAIL("too many places");
    if (r->kind == 1) { o->words = mix(o->words, words(l->words[side][k], 80)); o->uses--; continue; }
    if (r->kind == 0) { u->seat = (Seat *)l->place[side][k] + r->at + (reg - r->first); u->thing = u->seat->thing; u->hash = u->seat->plan; u->is_seat = true; if (u->seat->kind != (writes ? 2 : 1)) FAIL("a view of kind %d at %d", u->seat->kind, k); }
    else { u->thing = lies_at(l->place[side][k]); u->from = l->place[side][k] - (u64)u->thing->at; u->tells = writes && u->thing->home != 1; if (r->kind == 2 && u->from % 256) FAIL("values lie at %lx", (long)u->from); if (u->thing->home != 1 && !writes) { u->is_copied = true; u->len = length_of(u->thing, u->from); u->hash = words(u->thing->at + u->from, u->len); } }
    hold(l, u->thing);
  }
}
static void drawn(Obj *l, Order *o) {
  if (!l->pipe || !l->draw_root || l->pipe->root != l->draw_root) FAIL("a draw without its places"); if (!l->look[0]) FAIL("a draw without a shape");
  o->key = mix(l->pipe->key, l->look[0]); for (int i = 1; i < 4; i++) o->key = mix(o->key, l->look[i]); hold(l, l->pipe); memcpy(o->into, l->into, sizeof o->into); for (int i = 0; i < 9; i++) hold(l, l->into[i]);
  uses(l, o, 0, 0, l->draw_root); uses(l, o, 0, 1, l->draw_root);
}
static void l_draw(Obj *l, u32 corners, u32 copies, u32 first, u32 from) { Order *o = order(l, 3); drawn(l, o); o->n[0] = corners; o->n[1] = copies; o->n[2] = first; o->n[3] = from; }
static void l_told(Obj *l, Obj *how, u32 most, Obj *told, u64 at, Obj *count, u64 from) { Order *o = order(l, 3); drawn(l, o); o->a = told; o->n[0] = most; o->n[1] = l->mesh[1]; o->n[2] = l->more[1]; o->n[6] = at; hold(l, told); hold(l, count); if (l->mesh[0]) hold(l, lies_at(l->mesh[0])); if (l->more[0]) hold(l, lies_at(l->more[0])); }
static void l_run(Obj *l, u32 x, u32 y, u32 z) { Order *o = order(l, 2); if (!l->pipe || !l->work_root || l->pipe->root != l->work_root) FAIL("a run without its places"); o->key = l->pipe->key; o->n[0] = x; o->n[1] = y; o->n[2] = z; hold(l, l->pipe); uses(l, o, 1, 0, l->work_root); }
static void l_copy(Obj *l, Obj *to, u64 at, Obj *from, u64 first, u64 bytes) { if (at + bytes > to->len || first + bytes > from->len) FAIL("a copy beyond the end"); Order *o = order(l, 4); o->a = to; o->b = from; o->n[0] = at; o->n[1] = first; o->n[2] = bytes; hold(l, to); hold(l, from); }
typedef struct { Obj *thing; int kind; u64 from; int format; u32 w, h, d, pitch; } Spot;
static void l_picture(Obj *l, Spot *to, u32 x, u32 y, u32 z, Spot *from, void *box) { Order *o = order(l, 5); Spot *flat = to->kind == 1 ? to : from; o->a = to->thing; o->b = from->thing; o->n[0] = flat->from; o->n[1] = flat->kind == 1 ? flat->w : from->thing->w; o->n[2] = flat->kind == 1 ? flat->h : from->thing->h; o->n[3] = flat->pitch; N each = flat->format == 61 ? 1 : flat->format == 10 ? 8 : flat->format == 2 || flat->format == 3 ? 16 : 4; o->n[4] = o->n[1] * each; o->n[5] = x + 65536ull * y; hold(l, o->a); hold(l, o->b); }
static void l_shape(Obj *l, int shape) { l->look[0] = (u64)shape; }
static void l_ports(Obj *l, u32 count, void *p) { l->look[1] = words(p, 24); }
static void l_cuts(Obj *l, u32 count, void *p) { l->look[2] = words(p, 16); }
static void l_pipe(Obj *l, Obj *p) { l->pipe = p; }
typedef struct { int kind, flags; Obj *thing; u32 part; int before, after; } Barrier;
static void l_barrier(Obj *l, u32 count, Barrier *b) { for (u32 i = 0; i < count; i++) { Order *o = order(l, 1); o->a = b[i].thing; o->n[0] = (u64)b[i].kind; o->n[1] = (u64)b[i].before; o->n[2] = (u64)b[i].after; hold(l, o->a); } }
static void l_heaps(Obj *l, u32 count, Obj **heaps) { for (u32 i = 0; i < count; i++) hold(l, heaps[i]); }
static void l_work_root(Obj *l, Obj *r) { if (l->work_root != r) memset(l->has[1], 0, sizeof l->has[1]); l->work_root = r; }
static void l_draw_root(Obj *l, Obj *r) { if (l->draw_root != r) memset(l->has[0], 0, sizeof l->has[0]); l->draw_root = r; }
static void at_place(Obj *l, int side, u32 at, u64 place, int kind) { Obj *r = side ? l->work_root : l->draw_root; if (!r || at >= (u32)r->count || r->params[at].kind != kind) FAIL("place %d is not of kind %d", at, kind); l->place[side][at] = place; l->has[side][at] = true; }
static void l_wt(Obj *l, u32 at, u64 p) { at_place(l, 1, at, p, 0); }
static void l_dt(Obj *l, u32 at, u64 p) { at_place(l, 0, at, p, 0); }
static void few(u32 to, u32 count) { if (to + count > 20) FAIL("%d words at %d", count, to); }
static void l_wc(Obj *l, u32 at, u32 count, void *p, u32 to) { few(to, count); at_place(l, 1, at, 0, 1); if (!to) memset(l->words[1][at], 0, 80); memcpy(l->words[1][at] + to, p, count * 4); }
static void l_dc(Obj *l, u32 at, u32 count, void *p, u32 to) { few(to, count); at_place(l, 0, at, 0, 1); memcpy(l->words[0][at] + to, p, count * 4); }
static void l_wv(Obj *l, u32 at, u64 p) { at_place(l, 1, at, p, 2); }
static void l_dv(Obj *l, u32 at, u64 p) { at_place(l, 0, at, p, 2); }
static void l_wr(Obj *l, u32 at, u64 p) { at_place(l, 1, at, p, 3); }
static void l_dr(Obj *l, u32 at, u64 p) { at_place(l, 0, at, p, 3); }
static void l_ww(Obj *l, u32 at, u64 p) { at_place(l, 1, at, p, 4); }
static void l_dw(Obj *l, u32 at, u64 p) { at_place(l, 0, at, p, 4); }
static void l_targets(Obj *l, u32 count, Seat **first, int in_a_row, Seat **deep) { memset(l->into, 0, sizeof l->into); for (u32 i = 0; i < count; i++) l->into[i] = in_a_row ? (*first)[i].thing : first[i]->thing; if (deep) l->into[8] = (*deep)->thing; }
static void l_clear_deep(Obj *l, Seat *s, int flags, float deep, u32 stencil, u32 count, void *p) { Order *o = order(l, 6); o->a = s->thing; u32 v; memcpy(&v, &deep, 4); o->n[0] = v; o->n[4] = 1; hold(l, o->a); }
static void l_clear(Obj *l, Seat *s, float *c, u32 count, void *p) { Order *o = order(l, 6); o->a = s->thing; for (int i = 0; i < 4; i++) { u32 v; memcpy(&v, c + i, 4); o->n[i] = v; } hold(l, o->a); }
static void l_mesh(Obj *l, u64 *p) { if (!p) { l->mesh[0] = 0; return; } l->mesh[0] = p[0]; l->mesh[1] = p[1]; }
static void l_more(Obj *l, u32 first, u32 count, u64 *p) { if (!p) { l->more[0] = 0; return; } l->more[0] = p[0]; l->more[1] = p[1]; }
static void faces(Obj *c, u32 w, u32 h) { for (int i = 0; i < 3; i++) { Obj *o = c->into[i] = obj(RESOURCE); o->home = 1; o->w = w; o->h = h; o->now = 0xbad; } c->count = 0; }
typedef struct { u32 w, h; } Size;
static int f_chain(Obj *f, Obj *queue, void *window, Size *p, void *full, void *only, Obj **o) { *o = obj(CHAIN); faces(*o, p->w, p->h); return 0; }
static int f_window(Obj *f, void *window, u32 flags) { return 0; }
static int c_show(Obj *c, u32 step, u32 flags) { Obj *o = c->into[c->count]; o->waits++; put_sent((Sent){ .shown = o }); c->count = (c->count + 1) % 3; return 0; }
static int c_face(Obj *c, u32 i, void *id, Obj **o) { *o = c->into[i]; (*o)->refs++; return 0; }
static int c_size(Obj *c, u32 count, u32 w, u32 h, int format, u32 flags) { for (int i = 0; i < 3; i++) { if (c->into[i]->refs != 1) FAIL("a window changes its size while a picture of it is held"); drop(c->into[i]); } faces(c, w, h); return 0; }
static int c_most(Obj *c, u32 most) { return 0; }
static N c_ready(Obj *c) { alive[HANDLE]++; return 8; }
static u32 c_now(Obj *c) { return (u32)c->count; }
static void *b_at(Obj *b) { return b; }
static N b_size(Obj *b) { return sizeof *b; }
static int f_adapter(Obj *f, u32 i, Obj **o) { *o = obj(ADAPTER); return 0; }
static int a_told(Obj *a, void *into) { return 0; }
static void missing(void) { FAIL("a method that this stand-in lacks"); }
__attribute__((constructor)) static void begin(void) {
  for (int k = 0; k < KINDS; k++) { for (int i = 0; i < 64; i++) tables[k][i] = (void *)missing; tables[k][0] = (void *)asks; tables[k][1] = (void *)F_refs; tables[k][2] = (void *)drop; }
#define M(KIND, AT, RUN) tables[KIND][AT] = (void *)RUN;
  M(DEVICE, 8, d_queue) M(DEVICE, 9, d_allocator) M(DEVICE, 10, d_drawn) M(DEVICE, 11, d_worked) M(DEVICE, 12, d_list) M(DEVICE, 13, d_supports) M(DEVICE, 14, d_heap) M(DEVICE, 15, d_step) M(DEVICE, 16, d_root) M(DEVICE, 18, d_srv) M(DEVICE, 19, d_uav) M(DEVICE, 20, d_rtv) M(DEVICE, 21, d_dsv) M(DEVICE, 27, d_resource) M(DEVICE, 36, d_fence) M(DEVICE, 37, d_gone) M(DEVICE, 41, d_signature)
  M(QUEUE, 10, q_lists) M(QUEUE, 14, q_signal) M(ALLOCATOR, 8, a_reset) M(FENCE, 8, f_value) M(FENCE, 9, f_event) M(HEAP, 9, h_first) M(HEAP, 10, h_first) M(RESOURCE, 8, r_map) M(RESOURCE, 11, r_place)
  M(LIST, 9, l_close) M(LIST, 10, l_reset) M(LIST, 12, l_draw) M(LIST, 14, l_run) M(LIST, 15, l_copy) M(LIST, 16, l_picture) M(LIST, 20, l_shape) M(LIST, 21, l_ports) M(LIST, 22, l_cuts) M(LIST, 25, l_pipe) M(LIST, 26, l_barrier) M(LIST, 28, l_heaps) M(LIST, 29, l_work_root) M(LIST, 30, l_draw_root) M(LIST, 31, l_wt) M(LIST, 32, l_dt) M(LIST, 35, l_wc) M(LIST, 36, l_dc) M(LIST, 37, l_wv) M(LIST, 38, l_dv) M(LIST, 39, l_wr) M(LIST, 40, l_dr) M(LIST, 41, l_ww) M(LIST, 42, l_dw) M(LIST, 43, l_mesh) M(LIST, 44, l_more) M(LIST, 46, l_targets) M(LIST, 47, l_clear_deep) M(LIST, 48, l_clear) M(LIST, 59, l_told)
  M(BLOB, 3, b_at) M(BLOB, 4, b_size) M(FACTORY, 12, f_adapter) M(ADAPTER, 10, a_told)
  M(FACTORY, 15, f_chain) M(FACTORY, 8, f_window) M(CHAIN, 8, c_show) M(CHAIN, 9, c_face) M(CHAIN, 13, c_size) M(CHAIN, 31, c_most) M(CHAIN, 33, c_ready) M(CHAIN, 36, c_now)
}
int CreateDXGIFactory2(u32 flags, void *id, Obj **o) { *o = obj(FACTORY); return 0; }
int D3D12CreateDevice(Obj *adapter, int level, void *id, Obj **o) { *o = obj(DEVICE); return 0; }
typedef struct { int kind; u32 gap, a, b; u64 c; int seen, end; } Told;
typedef struct { int kind; u32 count, first, space, at; } Range;
typedef struct { u32 count; Told *all; } Whole;
int D3D12SerializeRootSignature(Whole *w, int version, Obj **o, void **why) {
  *o = obj(BLOB); (*o)->count = (int)w->count;
  for (u32 i = 0; i < w->count; i++) {
    Told *t = &w->all[i]; Param *p = &(*o)->params[i]; *p = (Param){ .kind = t->kind, .a = t->a, .b = t->b };
    if (t->kind == 0) { if (t->a != 1) FAIL("a table of %d parts", t->a); Range *r = (Range *)t->c; p->first = r->first; p->many = r->count; p->space = r->space; p->at = r->at == 0xffffffff ? 0 : r->at; p->is_write = r->kind == 1; }
  }
  return 0;
}
long a_handle(long by) { alive[HANDLE] += by; return 8; }
N a_window(void) { return 8; }
N living(N kind) { return kind < KINDS ? (N)alive[kind] : 0; }
