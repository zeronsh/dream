#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <unistd.h>
#include "../beside.h"
typedef uint64_t u64; typedef size_t N;
typedef struct Sel { void *run; const char *name; } Sel;
enum { PLAIN = 1, BUFFER, TEXTURE, LIBRARY, FUNCTION, DRAWN, KERNEL, DEEP, QUEUE, LIST, DRAWS, WORKS, COPIES, STRING, PLAN_TEX, PLAN_PIPE, PLAN_PASS, PLAN_DEEP, COLOR, OPTIONS, ERROR, POOL };
typedef struct Obj Obj;
typedef struct Class { int kind; } Class;
typedef struct { Obj *thing; N from; uint8_t *bytes; N len; } Bound;
typedef struct Order { int what; Obj *a, *b; N n[12]; double c[4]; Bound buf[2][31], tex[2][16]; Obj *state, *deep; N culls; N scissor[4]; Obj *targets[9]; N load[9]; double clear[9][4]; struct Order *next; } Order;
struct Obj {
  long refs; int kind;
  uint8_t *at; N len;
  u64 now; N w, h, format; bool is_dead;
  char *text;
  uint32_t reads_buf, writes_buf, reads_tex, writes_tex;
  Obj *one, *two; u64 key;
  Obj *part[9]; N set[16]; double dbl[4];
  Order *first, **last; bool is_done; int polls; Obj *list; Order now_order; Obj **held; N holds, room;
};
static Obj *waiting[4096]; static N waits;
static long alive[32];
__attribute__((destructor)) static void all_is_given_back(void) { for (int i = 0; i < 32; i++) if (alive[i]) { fprintf(stderr, "metal: %ld things of kind %d are never given back\n", alive[i], i); fflush(NULL); _exit(3); } }
static Obj *obj(int kind) { __atomic_add_fetch(&alive[kind], 1, __ATOMIC_SEQ_CST); Obj *o = calloc(1, sizeof *o); o->refs = 1; o->kind = kind; o->last = &o->first; return o; }
static void retain(Obj *o) { if (o && __atomic_load_n(&o->refs, __ATOMIC_SEQ_CST) < (1L << 40)) __atomic_add_fetch(&o->refs, 1, __ATOMIC_SEQ_CST); }
static void drop(Obj *o);
static u64 mix(u64 h, u64 v) { h ^= v + 0x9e3779b97f4a7c15ull + (h << 6) + (h >> 2); h *= 0xff51afd7ed558ccdull; return h ^ h >> 32; }
static u64 words(const uint8_t *p, N len) { u64 h = 7; for (N i = 0; i + 4 <= len; i += 4) { uint32_t w; memcpy(&w, p + i, 4); if (w) h = mix(mix(h, i), w); } return h; }
static u64 text_of(const char *s) { u64 h = 3; while (*s) h = mix(h, (uint8_t)*s++); return h; }
static void drop(Obj *o) {
  if (!o || o->refs >= (1L << 40)) return;
  if (__atomic_sub_fetch(&o->refs, 1, __ATOMIC_SEQ_CST) > 0) return;
  if (o->kind == LIST) { for (N i = 0; i < o->holds; i++) drop(o->held[i]); free(o->held); while (o->first) { Order *n = o->first->next; for (int s = 0; s < 2; s++) for (int i = 0; i < 31; i++) free(o->first->buf[s][i].bytes); free(o->first); o->first = n; } }
  if (o->kind == BUFFER) { memset(o->at, 0xdd, o->len); free(o->at); }
  if (o->kind == DRAWS || o->kind == WORKS) { for (int s = 0; s < 2; s++) for (int i = 0; i < 31; i++) free(o->now_order.buf[s][i].bytes); drop(o->list); }
  if (o->kind == COPIES) drop(o->list);
  if (o->kind == PLAN_PASS || o->kind == PLAN_PIPE) for (int i = 0; i < 9; i++) drop(o->part[i]);
  if (o->kind == DRAWN || o->kind == KERNEL) { drop(o->one); drop(o->two); }
  __atomic_sub_fetch(&alive[o->kind], 1, __ATOMIC_SEQ_CST); free(o->text); memset(o, 0xdd, sizeof *o); free(o);
}
static void hold(Obj *list, Obj *o) { if (!o) return; for (N i = 0; i < list->holds; i++) if (list->held[i] == o) return; if (list->holds == list->room) { list->room = list->room * 2 + 16; list->held = realloc(list->held, list->room * sizeof *list->held); } retain(o); list->held[list->holds++] = o; }
static void find(Obj *f, const char *s) {
    for (const char *p = s; (p = strstr(p, "[[")); p += 2) {
    int n; bool t = false;
    if (sscanf(p, "[[buffer(%d)", &n) == 1) t = false; else if (sscanf(p, "[[texture(%d)", &n) == 1) t = true; else continue;
    const char *b = p; int deep = 0; while (b > s) { b--; if (*b == ')' || *b == '>') deep++; else if ((*b == '(' || *b == '<')) { if (!deep) break; deep--; } else if (*b == ',' && !deep) break; }
    char part[400]; N len = (N)(p - b) < 399 ? (N)(p - b) : 399; memcpy(part, b, len); part[len] = 0;
    if (t) { f->reads_tex |= 1u << n; if (strstr(part, "write")) f->writes_tex |= 1u << n; }
    else { f->reads_buf |= 1u << n; if (!strstr(part, "const") && !strstr(part, "constant") && n != 7) f->writes_buf |= 1u << n; }
  }
}
static u64 given(Obj *f, Bound *buf, Bound *tex) {
  u64 h = f ? f->key : 1; if (!f) return h;
  for (int i = 0; i < 31; i++) if (f->reads_buf >> i & 1 && i != 7) { Bound b = buf[i]; if (b.bytes) h = mix(mix(h, i), words(b.bytes, b.len)); else if (b.thing) h = mix(mix(h, i), words(b.thing->at + b.from, b.thing->len - b.from)); else { fprintf(stderr, "metal: nothing is bound at %d\n", i); abort(); } }
  for (int i = 0; i < 16; i++) if (f->reads_tex >> i & 1) { if (!tex[i].thing) { fprintf(stderr, "metal: no texture is bound at %d\n", i); abort(); } h = mix(mix(h, 64 + i), tex[i].thing->now); }
  return h;
}
static void tells_in_its_own_place(Obj *l) {
  Obj *all[256]; u64 whose[256] = { 0 }; N count = 0, last = 0; Obj *room = NULL;
  for (Order *o = l->first; o; o = o->next) if (o->what == 2) return;
  for (Order *o = l->first; o; o = o->next) {
    if (o->what != 3 || !(o->state->one->reads_buf >> 7 & 1)) continue;
    Obj *f = o->state->one; Bound b = o->buf[0][7]; N k = b.from / 16;
    if (!b.thing || (room && room != b.thing)) { fprintf(stderr, "metal: no room for what goes wrong\n"); abort(); }
    if (k > 254 || count == 256) return;
    if (whose[k] && whose[k] != f->key) { fprintf(stderr, "metal: two kernels tell at %zu\n", k); abort(); }
    whose[k] = f->key; room = b.thing; if (k > last) last = k;
    N i = 0; while (i < count && all[i] != f) i++;
    if (i == count) all[count++] = f;
  }
  if (count && last >= count) { fprintf(stderr, "metal: a kernel tells at %zu of %zu\n", last, count); abort(); }
}
static void run(Obj *l) {
  if (l->is_done) return; l->is_done = true; tells_in_its_own_place(l);
  for (Order *o = l->first; o; o = o->next) { 
    if (o->what == 1) { for (int i = 0; i < 9; i++) if (o->targets[i] && o->load[i] == 2) { u64 h = 11; for (int k = 0; k < 4; k++) { u64 v; memcpy(&v, &o->clear[i][k], 8); if (v) h = mix(h, v + k); } o->targets[i]->now = h; } }
    else if (o->what == 2) {
      u64 h = mix(given(o->state->one, o->buf[0], o->tex[0]), given(o->state->two, o->buf[1], &o->tex[1][0]));
      h = mix(h, o->state->key); h = mix(h, o->deep ? o->deep->key : 0); h = mix(h, o->culls); for (int i = 0; i < 4; i++) h = mix(h, o->n[i]);
      for (int i = 0; i < 4; i++) h = mix(h, o->scissor[i]);
      if (o->a) h = mix(mix(h, words(o->a->at + o->n[4], o->a->len - o->n[4])), words(o->b->at + o->n[5], 20));
      for (int i = 0; i < 9; i++) if (o->targets[i]) o->targets[i]->now = mix(o->targets[i]->now, h + i);
    } else if (o->what == 3) {
      u64 h = given(o->state->one, o->buf[0], o->tex[0]); for (int i = 0; i < 6; i++) h = mix(h, o->n[i]);
      for (int i = 0; i < 31; i++) if (o->state->one->writes_buf >> i & 1 && o->buf[0][i].thing) { Bound b = o->buf[0][i]; u64 v = mix(h, i); if (b.thing->len - b.from >= 8) memcpy(b.thing->at + b.from, &v, 8); }
      for (int i = 0; i < 16; i++) if (o->state->one->writes_tex >> i & 1 && o->tex[0][i].thing) o->tex[0][i].thing->now = mix(h, 99 + i);
    } else if (o->what == 4) memmove(o->b->at + o->n[1], o->a->at + o->n[0], o->n[2]);
    else if (o->what == 5) { u64 h = 5; for (N y = 0; y < o->n[3]; y++) h = mix(h, words(o->a->at + o->n[0] + y * o->n[1], o->n[1])); bool whole = o->n[2] == o->b->w && o->n[3] == o->b->h; h = mix(mix(h, o->n[4]), o->n[5]); o->b->now = whole ? h : mix(o->b->now, h); }
    else if (o->what == 6) { u64 h = o->a->now; for (N y = 0; y < o->n[3]; y++) for (N x = 0; x + 8 <= o->n[1]; x += 8) { u64 v = mix(h, y * 65536 + x); memcpy(o->b->at + o->n[0] + y * o->n[1] + x, &v, 8); } }
    else if (o->what == 7) memset(o->a->at + o->n[0], (int)o->n[2], o->n[1]);
  }
}
static void until(Obj *l) { for (N i = 0; i < waits; i++) { run(waiting[i]); if (waiting[i] == l) { for (N k = 0; k <= i; k++) drop(waiting[k]); memmove(waiting, waiting + i + 1, (waits - i - 1) * sizeof *waiting); waits -= i + 1; return; } } }
static Order *order(Obj *l, int what) { Order *o = calloc(1, sizeof *o); o->what = what; *l->last = o; l->last = &o->next; return o; }
#define F(NAME, ...) NAME(Obj *self, Sel *s, ##__VA_ARGS__)
static Obj *F(m_new) { return obj(((Class *)self)->kind); }
static Obj *F(m_string, const char *b, N len, N how) { self->text = strndup(b, len); return self; }
static const char *F(m_utf8) { return self->text ? self->text : "none"; }
static N F(m_length) { return self->kind == BUFFER ? self->len : strlen(self->text); }
static Obj *F(m_name) { Obj *o = obj(STRING); o->text = strdup("stand-in"); return o; }
static bool F(m_family, long f) { return true; }
static bool F(m_responds, void *f) { return true; }
static void F(m_nothing, N a, N b, N c) {}
static void passed(char *text) {
  for (char *at = text; getenv("SHOWS_WHAT_IS_PASSED") && strstr(text, "In seen") && (at = strstr(at, "[[user(")); at++) fprintf(stderr, "%.*s ", (int)(strstr(at, "]]") - at - 2), at + 2);
  if (getenv("SHOWS_WHAT_IS_PASSED") && strstr(text, "In seen")) fputc('\n', stderr);
}
static Obj *F(m_library, Obj *text, Obj *how) { Obj *o = obj(LIBRARY); o->text = strdup(text->text); passed(o->text); return o; }
static Obj *F(m_function, Obj *name) { Obj *o = obj(FUNCTION); if (!strstr(self->text, name->text)) { return NULL; } o->text = strdup(name->text); o->key = mix(text_of(self->text), text_of(name->text)); find(o, self->text); return o; }
static Obj *F(m_pipeline, Obj *plan, Obj **e) { if (is_refused("a drawing")) return NULL; Obj *o = obj(DRAWN); o->one = plan->one; o->two = plan->two; retain(o->one); retain(o->two); u64 h = 1; for (int i = 0; i < 16; i++) h = mix(h, plan->set[i]); for (int i = 0; i < 9; i++) if (plan->part[i]) for (int k = 0; k < 16; k++) h = mix(h, plan->part[i]->set[k]); o->key = h; return o; }
static Obj *F(m_kernel, Obj *f, Obj **e) { if (is_refused("a kernel")) return NULL; Obj *o = obj(KERNEL); o->one = f; retain(f); return o; }
static Obj *F(m_queue) { return obj(QUEUE); }
static Obj *F(m_buffer, N len, N how) { Obj *o = obj(BUFFER); o->at = calloc(1, len + 64); o->len = len; return o; }
static Obj *F(m_texture, Obj *plan) { Obj *o = obj(TEXTURE); o->format = plan->set[0]; o->w = plan->set[1]; o->h = plan->set[2]; o->now = 0xbad; return o; }
static Obj *F(m_deep, Obj *plan) { Obj *o = obj(DEEP); o->key = mix(plan->set[5], plan->set[6]) | 1; return o; }
static N F(m_1024) { return self->kind == TEXTURE ? self->w : 1024; }
static N F(m_32) { return 32; }
static N F(m_height) { return self->h; }
static void *F(m_contents) { return self->at; }
static Obj *F(m_list) { Obj *o = obj(LIST); return o; }
static Obj *encoder(Obj *l, int kind) { Obj *o = obj(kind); o->list = l; retain(l); return o; }
static Obj *F(m_draws, Obj *plan) { Obj *e = encoder(self, DRAWS); Order *o = order(self, 1); for (int i = 0; i < 9; i++) if (plan->part[i] && plan->part[i]->one) { Obj *p = plan->part[i]; o->targets[i] = p->one; hold(self, p->one); o->load[i] = p->set[8]; memcpy(o->clear[i], p->dbl, 32); } memcpy(e->now_order.targets, o->targets, sizeof o->targets); return e; }
static Obj *F(m_works) { return encoder(self, WORKS); }
static Obj *F(m_copies) { return encoder(self, COPIES); }
static void F(m_commit) { if (waits == 4096) until(waiting[4095]); retain(self); waiting[waits++] = self; }
static void F(m_wait) { until(self); }
static N F(m_status) { if (!self->is_done && ++self->polls > 3) until(self); return self->is_done ? 4 : 3; }
static double F(m_time) { return 0; }
static Obj *F(m_none) { return NULL; }
static Obj *F(m_face) { Obj *o = obj(TEXTURE); o->w = o->h = 64; o->now = 0xbad; return o; }
static void bind(Obj *e, int side, Obj *b, N from, N at) { Bound *x = &e->now_order.buf[side][at]; free(x->bytes); *x = (Bound){ b, from, 0, 0 }; if (b->kind != BUFFER) { fprintf(stderr, "metal: no buffer\n"); abort(); } if (from >= b->len) { fprintf(stderr, "metal: beyond\n"); abort(); } hold(e->list, b); }
static void bytes(Obj *e, int side, uint8_t *b, N len, N at) { Bound *x = &e->now_order.buf[side][at]; free(x->bytes); *x = (Bound){ 0, 0, malloc(len), len }; memcpy(x->bytes, b, len); }
static void picture(Obj *e, int side, Obj *t, N at) { if (t->kind != TEXTURE) { fprintf(stderr, "metal: no texture\n"); abort(); } e->now_order.tex[side][at].thing = t; hold(e->list, t); }
static void F(m_vb, Obj *b, N from, N at) { bind(self, 0, b, from, at); }
static void F(m_fb, Obj *b, N from, N at) { bind(self, 1, b, from, at); }
static void F(m_vv, uint8_t *b, N n, N at) { bytes(self, 0, b, n, at); }
static void F(m_fv, uint8_t *b, N n, N at) { bytes(self, 1, b, n, at); }
static void F(m_vt, Obj *t, N at) { picture(self, 0, t, at); }
static void F(m_ft, Obj *t, N at) { picture(self, 1, t, at); }
typedef struct { N n[4]; } Four; typedef struct { N n[3]; } Three; typedef struct { N n[2]; } Two; typedef struct { double n[4]; } Reals;
static void F(m_scissor, Four a) { memcpy(self->now_order.scissor, a.n, 32); }
static void F(m_state, Obj *p) { self->now_order.state = p; hold(self->list, p); }
static void F(m_depth, Obj *p) { self->now_order.deep = p; hold(self->list, p); }
static void F(m_culls, N how) { self->now_order.culls = how; }
static Order *put(Obj *e, int what) { Order *o = order(e->list, what), *n = o->next; *o = e->now_order; o->what = what; o->next = NULL; for (int s = 0; s < 2; s++) for (int i = 0; i < 31; i++) if (o->buf[s][i].bytes) { uint8_t *b = malloc(o->buf[s][i].len); memcpy(b, o->buf[s][i].bytes, o->buf[s][i].len); o->buf[s][i].bytes = b; } if (!o->state) { fprintf(stderr, "metal: no state\n"); abort(); } return o; }
static void F(m_draw, N kind, N start, N count, N copies) { Order *o = put(self, 2); o->n[0] = kind; o->n[1] = start; o->n[2] = count; o->n[3] = copies; }
static void F(m_draw1, N kind, N start, N count) { m_draw(self, s, kind, start, count, 1); }
static void F(m_told, N kind, N of, Obj *ix, N from, Obj *told, N at) { Order *o = put(self, 2); o->a = ix; o->b = told; o->n[0] = kind; o->n[4] = from; o->n[5] = at; hold(self->list, ix); hold(self->list, told); }
static void F(m_end) { }
static void F(m_threads, Three a, Three b) { if (!a.n[0] || !a.n[1] || !a.n[2]) { fprintf(stderr, "metal: a run of nothing\n"); abort(); } Order *o = put(self, 3); memcpy(o->n, a.n, 24); memcpy(o->n + 3, b.n, 24); }
static void F(m_copy, Obj *a, N from, Obj *b, N to, N n) { Order *o = order(self->list, 4); o->a = a; o->b = b; o->n[0] = from; o->n[1] = to; o->n[2] = n; hold(self->list, a); hold(self->list, b); }
static void F(m_copy_in, Obj *a, N from, N row, N whole, Three size, Obj *t, N slice, N level, Three at) { Order *o = order(self->list, 5); o->a = a; o->b = t; o->n[0] = from; o->n[1] = row; o->n[2] = size.n[0]; o->n[3] = size.n[1]; o->n[4] = at.n[0]; o->n[5] = at.n[1]; hold(self->list, a); hold(self->list, t); }
static void F(m_copy_out, Obj *t, N slice, N level, Three at, Three size, Obj *b, N from, N row, N whole) { Order *o = order(self->list, 6); o->a = t; o->b = b; o->n[0] = from; o->n[1] = row; o->n[2] = size.n[0]; o->n[3] = size.n[1]; hold(self->list, b); hold(self->list, t); }
static void F(m_fill, Obj *b, Two r, uint8_t v) { Order *o = order(self->list, 7); o->a = b; o->n[0] = r.n[0]; o->n[1] = r.n[1]; o->n[2] = v; hold(self->list, b); }
#define SET(NAME, I) static void F(NAME, N v) { self->set[I] = v; }
SET(s_format, 0) SET(s_width, 1) SET(s_height, 2) SET(s_usage, 3) SET(s_mode, 4) SET(s_compare, 5) SET(s_write, 6) SET(s_deepformat, 7) SET(s_load, 8) SET(s_store, 9)
SET(s_b0, 10) SET(s_b1, 11) SET(s_b2, 12) SET(s_b3, 13)
static void F(s_blend, bool v) { self->set[14] = v; }
static void F(s_one, Obj *o) { self->one = o; }
static void F(s_two, Obj *o) { self->two = o; }
static void F(s_texture, Obj *o) { self->one = o; }
static void F(s_clear, Reals r) { memcpy(self->dbl, r.n, 32); }
static void F(s_cleardeep, double r) { self->dbl[0] = r; }
static Obj *F(m_self) { return self; }
static Obj *F(m_at, N i) { if (!self->part[i]) self->part[i] = obj(COLOR); return self->part[i]; }
static Obj *F(m_deeppart) { return m_at(self, s, 8); }

#define SPOKEN(L, NAME, RUN) static Sel said_##L = { (void *)RUN, NAME }; Sel *heard_##L __asm__("\"sel$" NAME "\"") = &said_##L;
#define SAID(L, NAME, RUN) SPOKEN(L, NAME, RUN)
#define S(NAME, RUN) SAID(__COUNTER__, NAME, RUN)
S("GPUEndTime", m_time)
S("GPUStartTime", m_time)
S("UTF8String", m_utf8)
S("blitCommandEncoder", m_copies)
S("code", m_height)
S("colorAttachments", m_self)
S("commandBuffer", m_list)
S("commit", m_commit)
S("computeCommandEncoder", m_works)
S("contents", m_contents)
S("copyFromBuffer:sourceOffset:sourceBytesPerRow:sourceBytesPerImage:sourceSize:toTexture:destinationSlice:destinationLevel:destinationOrigin:", m_copy_in)
S("copyFromBuffer:sourceOffset:toBuffer:destinationOffset:size:", m_copy)
S("copyFromTexture:sourceSlice:sourceLevel:sourceOrigin:sourceSize:toBuffer:destinationOffset:destinationBytesPerRow:destinationBytesPerImage:", m_copy_out)
S("depthAttachment", m_deeppart)
S("dispatchThreads:threadsPerThreadgroup:", m_threads)
S("domain", m_none)
S("drawIndexedPrimitives:indexType:indexBuffer:indexBufferOffset:indirectBuffer:indirectBufferOffset:", m_told)
S("drawPrimitives:vertexStart:vertexCount:", m_draw1)
S("drawPrimitives:vertexStart:vertexCount:instanceCount:", m_draw)
S("endEncoding", m_end)
S("error", m_none)
S("fillBuffer:range:value:", m_fill)
S("height", m_height)
S("initWithBytes:length:encoding:", m_string)
S("isEqualToString:", m_family)
S("length", m_length)
S("localizedDescription", m_none)
S("maxTotalThreadsPerThreadgroup", m_1024)
S("name", m_name)
S("new", m_new)
S("newBufferWithLength:options:", m_buffer)
S("newCommandQueue", m_queue)
S("newComputePipelineStateWithFunction:error:", m_kernel)
S("newDepthStencilStateWithDescriptor:", m_deep)
S("newFunctionWithName:", m_function)
S("newLibraryWithSource:options:error:", m_library)
S("newRenderPipelineStateWithDescriptor:error:", m_pipeline)
S("newTextureWithDescriptor:", m_texture)
S("nextDrawable", m_face)
S("objectAtIndexedSubscript:", m_at)
S("present", m_nothing)
S("presentDrawable:", m_nothing)
S("renderCommandEncoderWithDescriptor:", m_draws)
S("respondsToSelector:", m_responds)
S("setBlendingEnabled:", s_blend)
S("setBuffer:offset:atIndex:", m_vb)
S("setBytes:length:atIndex:", m_vv)
S("setClearColor:", s_clear)
S("setClearDepth:", s_cleardeep)
S("setComputePipelineState:", m_state)
S("setContentsScale:", m_nothing)
S("setCullMode:", m_culls)
S("setDepthAttachmentPixelFormat:", s_deepformat)
S("setDepthCompareFunction:", s_compare)
S("setDepthStencilState:", m_depth)
S("setDepthWriteEnabled:", s_write)
S("setDestinationAlphaBlendFactor:", s_b0)
S("setDestinationRGBBlendFactor:", s_b1)
S("setDevice:", m_nothing)
S("setDrawableSize:", m_nothing)
S("setFastMathEnabled:", m_nothing)
S("setFragmentBuffer:offset:atIndex:", m_fb)
S("setFragmentBytes:length:atIndex:", m_fv)
S("setFragmentFunction:", s_two)
S("setFragmentTexture:atIndex:", m_ft)
S("setFrontFacingWinding:", m_nothing)
S("setHeight:", s_height)
S("setLayer:", m_nothing)
S("setLoadAction:", s_load)
S("setMathMode:", m_nothing)
S("setPixelFormat:", s_format)
S("setPresentsWithTransaction:", m_nothing)
S("setRenderPipelineState:", m_state)
S("setScissorRect:", m_scissor)
S("setSourceAlphaBlendFactor:", s_b2)
S("setSourceRGBBlendFactor:", s_b3)
S("setStorageMode:", s_mode)
S("setStoreAction:", s_store)
S("setTexture:", s_texture)
S("setTexture:atIndex:", m_vt)
S("setUsage:", s_usage)
S("setVertexBuffer:offset:atIndex:", m_vb)
S("setVertexBytes:length:atIndex:", m_vv)
S("setVertexFunction:", s_one)
S("setVertexTexture:atIndex:", m_vt)
S("setWantsLayer:", m_nothing)
S("setWidth:", s_width)
S("status", m_status)
S("supportsFamily:", m_family)
S("texture", m_self)
S("threadExecutionWidth", m_32)
S("waitUntilCompleted", m_wait)
S("waitUntilScheduled", m_nothing)
S("width", m_1024)
#define CLASS(NAME, K) Class c_##NAME __asm__("OBJC_CLASS_$_" #NAME) = { K };
CLASS(NSString, STRING) CLASS(NSError, ERROR) CLASS(NSObject, PLAIN) CLASS(MTLTextureDescriptor, PLAN_TEX) CLASS(MTLRenderPipelineDescriptor, PLAN_PIPE) CLASS(MTLRenderPassDescriptor, PLAN_PASS) CLASS(MTLDepthStencilDescriptor, PLAN_DEEP) CLASS(MTLCompileOptions, OPTIONS) CLASS(NSView, PLAIN) CLASS(CAMetalLayer, PLAIN)
#if defined(__x86_64__)
#define JUMPS "jmp *(%rsi)\n"
#else
#define JUMPS "ldr x16, [x1]\nbr x16\n"
#endif
__asm__(".text\n.globl objc_msgSend\n.type objc_msgSend, %function\nobjc_msgSend:\n" JUMPS);
Obj *objc_retain(Obj *o) { retain(o); return o; }
void objc_release(Obj *o) { drop(o); }
Obj *objc_alloc(Class *c) { return obj(c->kind); }
Obj *objc_claimAutoreleasedReturnValue(Obj *o) { return o; }
Obj *objc_retainAutoreleasedReturnValue(Obj *o) { retain(o); return o; }
void *objc_autoreleasePoolPush(void) { return (void *)8; }
void objc_autoreleasePoolPop(void *p) {}
Sel *sel_registerName(const char *n) { static Sel some[64]; static N have; for (N i = 0; i < have; i++) if (!strcmp(some[i].name, n)) return &some[i]; some[have] = (Sel){ (void *)m_none, strdup(n) }; return &some[have++]; }
Obj *MTLCreateSystemDefaultDevice(void) { return obj(PLAIN); }
N a_window(void) { static Obj *window; if (!window) { window = obj(PLAIN); alive[PLAIN]--; } return (N)window; }
N living(N kind) { return kind < 32 ? (N)alive[kind] : 0; }
typedef struct { long count; } Sema;
void *dispatch_get_global_queue(long a, unsigned long b) { return (void *)8; }
void dispatch_async_f(void *q, void *given, void (*run)(void *)) { run(given); }
void *dispatch_semaphore_create(long n) { Sema *s = calloc(1, sizeof *s); s->count = n; return s; }
long dispatch_semaphore_signal(Sema *s) { s->count++; return 0; }
long dispatch_semaphore_wait(Sema *s, u64 t) { if (s->count-- <= 0) { fprintf(stderr, "metal: waits forever\n"); abort(); } return 0; }
void dispatch_release(void *s) { free(s); }
