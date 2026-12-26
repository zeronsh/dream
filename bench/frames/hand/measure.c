#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#include <windows.h>
#include <psapi.h>
#undef near
#undef NEAR
#undef far
#undef FAR
#undef OUT
#define OUT __declspec(dllexport)
#else
#include <pthread.h>
#include <sys/resource.h>
#define OUT __attribute__((visibility("default")))
#endif
#ifdef __x86_64__
#include <smmintrin.h>
#endif
#include <vulkan/vulkan.h>
#include <vulkan/vk_layer.h>

#define MOST 8192
#define ROOMS 65536
#define LISTS 8192
#define PARTS 32
#define COUNT(a) (sizeof(a) / sizeof(*(a)))

typedef struct { VkDeviceMemory own; uint64_t bytes; uint32_t kind; char *at, *old; uint64_t mapped; } Room;
typedef struct { double work, submit, wait; } Row;
typedef struct { VkCommandBuffer own; uint32_t base, count; char kinds[PARTS + 1]; } Parted;

static struct {
    PFN_vkGetInstanceProcAddr of_instance;
    PFN_vkGetDeviceProcAddr of_device;
    VkInstance instance;
    VkPhysicalDevice physical;
    VkDevice device;
    PFN_vkSetDeviceLoaderData load;
    uint32_t family;
    float period;
    uint32_t bits;
    VkPhysicalDeviceMemoryProperties memory;
    char name[256];
    VkQueryPool stamps;
    VkCommandPool pool;
    VkCommandBuffer lists[2 * MOST];
    Row rows[MOST];
    uint64_t count, others;
    double last, waited, process_at, process_from, process_to, wall_from, wall_to;
    uint64_t from_at;
    uint64_t near, far, near_peak, far_peak, allocations, sent;
    Room rooms[ROOMS];
    uint32_t room_count;
    int counts, alone, is_told, frames, parts;
    const char *code, *swap;
    struct { int near, host, index, indirect, usage, uniform, split; uint32_t places; } tries;
    struct { VkCommandBuffer own, lead; int is_begun, has_copied, is_past; } splits[8];
    PFN_vkBeginCommandBuffer begins;
    PFN_vkEndCommandBuffer ends;
    int kind_near;
    VkQueryPool part_stamps;
    Parted parted[LISTS];
    uint32_t parted_count, sent_lists[MOST][8], swapped;
#ifdef _WIN32
    DWORD thread;
#else
    pthread_t thread;
#endif
} m;

#ifdef _WIN32
static double rate;
static double now(void) {
    ULONG64 n;
    QueryThreadCycleTime(GetCurrentThread(), &n);
    return (double)n * rate;
}
static double wall(void) {
    LARGE_INTEGER n, f;
    QueryPerformanceCounter(&n);
    QueryPerformanceFrequency(&f);
    return (double)n.QuadPart * 1e6 / (double)f.QuadPart;
}
static void set_rate(void) {
    double a = wall(), x = 0;
    uint64_t from = __builtin_ia32_rdtsc();
    while ((x = wall() - a) < 20000) {}
    rate = x / (double)(__builtin_ia32_rdtsc() - from);
}
static double whole(void) {
    ULONG64 n;
    QueryProcessCycleTime(GetCurrentProcess(), &n);
    return (double)n * rate;
}
static uint64_t resident(void) {
    PROCESS_MEMORY_COUNTERS_EX p;
    GetProcessMemoryInfo(GetCurrentProcess(), (PROCESS_MEMORY_COUNTERS *)&p, sizeof p);
    return p.PeakWorkingSetSize;
}
#else
static double clock_of(clockid_t c) {
    struct timespec t;
    clock_gettime(c, &t);
    return (double)t.tv_sec * 1e6 + (double)t.tv_nsec / 1e3;
}
static double now(void) { return clock_of(CLOCK_THREAD_CPUTIME_ID); }
static double whole(void) { return clock_of(CLOCK_PROCESS_CPUTIME_ID); }
static double wall(void) { return clock_of(CLOCK_MONOTONIC); }
static void set_rate(void) {}
static uint64_t resident(void) {
    struct rusage r;
    getrusage(RUSAGE_SELF, &r);
    return (uint64_t)r.ru_maxrss * 1024;
}
#endif

#define NEXT(name) ((PFN_##name)next_##name)
#define CALLS(X) X(vkQueueSubmit) X(vkQueueSubmit2) X(vkQueueSubmit2KHR) X(vkWaitForFences) X(vkWaitSemaphores) X(vkWaitSemaphoresKHR) X(vkDeviceWaitIdle) X(vkQueueWaitIdle) X(vkAllocateMemory) X(vkFreeMemory) X(vkMapMemory) X(vkUnmapMemory) X(vkCreateDescriptorSetLayout) X(vkCreatePipelineLayout) X(vkCreateShaderModule) X(vkDestroyDevice)
#define TRIES(X) X(vkCreateImage) X(vkCreateBuffer) X(vkCmdPipelineBarrier2) X(vkCmdPushDescriptorSetKHR) X(vkCmdCopyBuffer) X(vkCmdBeginRendering) X(vkCmdDispatch) X(vkCmdDispatchIndirect) X(vkCmdFillBuffer) X(vkCmdUpdateBuffer)
#define KEEPING(X) \
    X(vkBeginCommandBuffer, begins, (VkCommandBuffer a, const VkCommandBufferBeginInfo *b), (a, b)) \
    X(vkEndCommandBuffer, ends, (VkCommandBuffer a), (a)) \
    X(vkResetCommandPool, resets, (VkDevice a, VkCommandPool b, VkCommandPoolResetFlags c), (a, b, c)) \
    X(vkResetFences, fences, (VkDevice a, uint32_t b, const VkFence *c), (a, b, c)) \
    X(vkGetFenceStatus, fences, (VkDevice a, VkFence b), (a, b)) \
    X(vkGetSemaphoreCounterValue, fences, (VkDevice a, VkSemaphore b, uint64_t *c), (a, b, c)) \
    X(vkAllocateCommandBuffers, creates, (VkDevice a, const VkCommandBufferAllocateInfo *b, VkCommandBuffer *c), (a, b, c)) \
    X(vkCreateCommandPool, creates, (VkDevice a, const VkCommandPoolCreateInfo *b, const VkAllocationCallbacks *c, VkCommandPool *d), (a, b, c, d)) \
    X(vkCreateFence, creates, (VkDevice a, const VkFenceCreateInfo *b, const VkAllocationCallbacks *c, VkFence *d), (a, b, c, d)) \
    X(vkCreateBuffer, creates, (VkDevice a, const VkBufferCreateInfo *b, const VkAllocationCallbacks *c, VkBuffer *d), (a, b, c, d)) \
    X(vkCreateSemaphore, creates, (VkDevice a, const VkSemaphoreCreateInfo *b, const VkAllocationCallbacks *c, VkSemaphore *d), (a, b, c, d))
#define PLAIN(X) \
    X(vkCmdBindPipeline, binds_pipeline, (VkCommandBuffer a, VkPipelineBindPoint b, VkPipeline c), (a, b, c)) \
    X(vkCmdBindDescriptorSets, binds_places, (VkCommandBuffer a, VkPipelineBindPoint b, VkPipelineLayout c, uint32_t d, uint32_t e, const VkDescriptorSet *f, uint32_t g, const uint32_t *h), (a, b, c, d, e, f, g, h)) \
    X(vkCmdPushDescriptorSetKHR, binds_places, (VkCommandBuffer a, VkPipelineBindPoint b, VkPipelineLayout c, uint32_t d, uint32_t e, const VkWriteDescriptorSet *f), (a, b, c, d, e, f)) \
    X(vkCmdPushConstants, pushes, (VkCommandBuffer a, VkPipelineLayout b, VkShaderStageFlags c, uint32_t d, uint32_t e, const void *f), (a, b, c, d, e, f)) \
    X(vkCmdBindIndexBuffer, binds_indices, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, VkIndexType d), (a, b, c, d)) \
    X(vkCmdPipelineBarrier, barriers, (VkCommandBuffer a, VkPipelineStageFlags b, VkPipelineStageFlags c, VkDependencyFlags d, uint32_t e, const VkMemoryBarrier *f, uint32_t g, const VkBufferMemoryBarrier *h, uint32_t i, const VkImageMemoryBarrier *j), (a, b, c, d, e, f, g, h, i, j)) \
    X(vkCmdPipelineBarrier2, barriers, (VkCommandBuffer a, const VkDependencyInfo *b), (a, b)) \
    X(vkCmdPipelineBarrier2KHR, barriers, (VkCommandBuffer a, const VkDependencyInfo *b), (a, b)) \
    X(vkCmdBeginRendering, passes, (VkCommandBuffer a, const VkRenderingInfo *b), (a, b)) \
    X(vkCmdBeginRenderPass, passes, (VkCommandBuffer a, const VkRenderPassBeginInfo *b, VkSubpassContents c), (a, b, c)) \
    X(vkCmdBeginRenderPass2, passes, (VkCommandBuffer a, const VkRenderPassBeginInfo *b, const VkSubpassBeginInfo *c), (a, b, c)) \
    X(vkCmdEndRenderPass, others, (VkCommandBuffer a), (a)) \
    X(vkCmdEndRenderPass2, others, (VkCommandBuffer a, const VkSubpassEndInfo *b), (a, b)) \
    X(vkCmdEndRendering, others, (VkCommandBuffer a), (a)) \
    X(vkCmdSetViewport, others, (VkCommandBuffer a, uint32_t b, uint32_t c, const VkViewport *d), (a, b, c, d)) \
    X(vkCmdSetScissor, others, (VkCommandBuffer a, uint32_t b, uint32_t c, const VkRect2D *d), (a, b, c, d)) \
    X(vkCmdSetStencilReference, others, (VkCommandBuffer a, VkStencilFaceFlags b, uint32_t c), (a, b, c)) \
    X(vkCmdSetBlendConstants, others, (VkCommandBuffer a, const float b[4]), (a, b)) \
    X(vkCmdDraw, draws, (VkCommandBuffer a, uint32_t b, uint32_t c, uint32_t d, uint32_t e), (a, b, c, d, e)) \
    X(vkCmdDrawIndexed, draws, (VkCommandBuffer a, uint32_t b, uint32_t c, uint32_t d, int32_t e, uint32_t f), (a, b, c, d, e, f)) \
    X(vkCmdDrawIndirect, draws, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, uint32_t d, uint32_t e), (a, b, c, d, e)) \
    X(vkCmdDrawIndexedIndirect, draws, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, uint32_t d, uint32_t e), (a, b, c, d, e)) \
    X(vkCmdDispatch, dispatches, (VkCommandBuffer a, uint32_t b, uint32_t c, uint32_t d), (a, b, c, d)) \
    X(vkCmdDispatchIndirect, dispatches, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c), (a, b, c)) \
    X(vkCmdCopyBuffer, copies, (VkCommandBuffer a, VkBuffer b, VkBuffer c, uint32_t d, const VkBufferCopy *e), (a, b, c, d, e)) \
    X(vkCmdCopyBufferToImage, copies, (VkCommandBuffer a, VkBuffer b, VkImage c, VkImageLayout d, uint32_t e, const VkBufferImageCopy *f), (a, b, c, d, e, f)) \
    X(vkCmdFillBuffer, copies, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, VkDeviceSize d, uint32_t e), (a, b, c, d, e)) \
    X(vkCmdUpdateBuffer, copies, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, VkDeviceSize d, const void *e), (a, b, c, d, e))

static struct { uint64_t binds_pipeline, binds_places, pushes, binds_indices, barriers, passes, draws, dispatches, copies, begins, ends, resets, fences, creates, others, t_others, t_begins, t_ends, t_resets, t_fences, t_creates, t_binds_pipeline, t_binds_places, t_pushes, t_binds_indices, t_barriers, t_passes, t_draws, t_dispatches, t_copies; } n, n_from;

static uint64_t ticks(void) {
#if defined(__x86_64__)
    return __builtin_ia32_rdtsc();
#else
    return 0;
#endif
}

typedef struct { uint64_t own, samplers; } Layout;
typedef struct { VkCommandBuffer own; uint64_t has[2]; int shows[2]; VkPipelineLayout with[2]; } List;
static Layout set_layouts[1024], layouts[1024];
static List pushed_in[64];
static uint32_t set_layout_count, layout_count, list_count;
static uint64_t unpushed_samplers;

static uint64_t samplers_of(const Layout *all, uint32_t count, uint64_t own) {
    for (uint32_t i = count; i--;) if (all[i].own == own) return all[i].samplers;
    return 0;
}
static List *list_of(VkCommandBuffer own) {
    for (uint32_t i = 0; i < list_count; i++) if (pushed_in[i].own == own) return &pushed_in[i];
    if (list_count == COUNT(pushed_in)) return NULL;
    pushed_in[list_count].own = own;
    return &pushed_in[list_count++];
}
static void begun(VkCommandBuffer own) {
    List *l = list_of(own);
    if (l) *l = (List){ own };
}
static void pushed(VkCommandBuffer own, VkPipelineBindPoint point, VkPipelineLayout with, uint32_t count, const VkWriteDescriptorSet *all) {
    List *l = list_of(own);
    if (!l || point > 1) return;
    if (l->with[point] != with) l->has[point] = 0, l->shows[point] = 0;
    l->with[point] = with;
    for (uint32_t i = 0; i < count; i++) l->shows[point] |= all[i].descriptorType == VK_DESCRIPTOR_TYPE_SAMPLED_IMAGE;
    for (uint32_t i = 0; i < count; i++) if (all[i].dstBinding < 64) l->has[point] |= (uint64_t)1 << all[i].dstBinding;
}
static void uses(VkCommandBuffer own, VkPipelineBindPoint point) {
    List *l = list_of(own);
    if (l && l->shows[point] && samplers_of(layouts, layout_count, (uint64_t)l->with[point]) & ~l->has[point]) unpushed_samplers++;
}

#define X(name) static PFN_vkVoidFunction next_##name;
CALLS(X) X(vkCreateImage)
X(vkCmdResetQueryPool) X(vkCmdWriteTimestamp) X(vkGetQueryPoolResults)
#undef X

static Parted *parted_of(VkCommandBuffer own) {
    for (uint32_t i = m.parted_count; i--;) if (m.parted[i].own == own) return &m.parted[i];
    return NULL;
}
static void begin_parts(VkCommandBuffer own) {
    if (!m.part_stamps || m.parted_count == LISTS) return;
    uint32_t i = m.parted_count++;
    m.parted[i] = (Parted){ own, i * (PARTS + 1), 0, "" };
    NEXT(vkCmdResetQueryPool)(own, m.part_stamps, m.parted[i].base, PARTS + 1);
    NEXT(vkCmdWriteTimestamp)(own, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, m.part_stamps, m.parted[i].base);
}
static char kind_of(const char *name) {
    return strstr(name, "Dispatch") ? 'k' : strstr(name, "CmdEndRender") ? 'p' : strstr(name, "CmdCopy") || strstr(name, "CmdFill") || strstr(name, "CmdUpdate") ? 'c' : 0;
}
static void end_part(VkCommandBuffer own, char kind) {
    Parted *p = m.part_stamps && kind ? parted_of(own) : NULL;
    if (!p || p->count == PARTS) return;
    p->kinds[p->count++] = kind;
    NEXT(vkCmdWriteTimestamp)(own, VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT, m.part_stamps, p->base + p->count);
}
static void send_parts(uint32_t at, uint32_t count, VkCommandBuffer own) {
    Parted *p = m.part_stamps && m.count < MOST ? parted_of(own) : NULL;
    if (p && at < 8 && at < count) m.sent_lists[m.count][at] = (uint32_t)(p - m.parted) + 1;
}
#define X(name, group, takes, gives) static PFN_vkVoidFunction next_##name; static VKAPI_ATTR void VKAPI_CALL m_##name takes { n.group++; X_##name if (m.alone) return; uint64_t t_ = ticks(); NEXT(name) gives; n.t_##group += ticks() - t_; if (m.parts) end_part(a, kind_of(#name)); }
#define X_vkCmdBindPipeline
#define X_vkCmdBindDescriptorSets
#define X_vkCmdPushDescriptorSetKHR pushed(a, b, c, e, f);
#define X_vkCmdPushConstants m.sent += e;
#define X_vkCmdBindIndexBuffer
#define X_vkCmdPipelineBarrier
#define X_vkCmdPipelineBarrier2
#define X_vkCmdPipelineBarrier2KHR
#define X_vkCmdBeginRendering
#define X_vkCmdBeginRenderPass
#define X_vkCmdBeginRenderPass2
#define X_vkCmdEndRenderPass
#define X_vkCmdEndRenderPass2
#define X_vkCmdEndRendering
#define X_vkCmdSetViewport
#define X_vkCmdSetScissor
#define X_vkCmdSetStencilReference
#define X_vkCmdSetBlendConstants
#define X_vkCmdDraw uses(a, VK_PIPELINE_BIND_POINT_GRAPHICS);
#define X_vkCmdDrawIndexed uses(a, VK_PIPELINE_BIND_POINT_GRAPHICS);
#define X_vkCmdDrawIndirect uses(a, VK_PIPELINE_BIND_POINT_GRAPHICS);
#define X_vkCmdDrawIndexedIndirect uses(a, VK_PIPELINE_BIND_POINT_GRAPHICS);
#define X_vkCmdDispatch uses(a, VK_PIPELINE_BIND_POINT_COMPUTE);
#define X_vkCmdDispatchIndirect uses(a, VK_PIPELINE_BIND_POINT_COMPUTE);
#define X_vkCmdCopyBuffer
#define X_vkCmdCopyBufferToImage
#define X_vkCmdFillBuffer
#define X_vkCmdUpdateBuffer m.sent += d;
PLAIN(X)
#undef X
#define X(name, group, takes, gives) static PFN_vkVoidFunction next_##name; static VKAPI_ATTR VkResult VKAPI_CALL m_##name takes { n.group++; if (!strcmp(#name, "vkBeginCommandBuffer")) begun((VkCommandBuffer)a); uint64_t t_ = ticks(); VkResult r_ = NEXT(name) gives; n.t_##group += ticks() - t_; if (m.parts && !strcmp(#name, "vkBeginCommandBuffer")) begin_parts((VkCommandBuffer)a); return r_; }
KEEPING(X)
#undef X

static int is_kept(uint32_t place) { return !m.tries.places || m.tries.places >> place & 1; }
static int is_wrapped(void) { return m.counts || m.alone || m.parts; }

static VkResult make_places(VkDevice a, const VkDescriptorSetLayoutCreateInfo *b, const VkAllocationCallbacks *c, VkDescriptorSetLayout *d) {
    VkDescriptorSetLayoutBinding all[64];
    VkDescriptorSetLayoutCreateInfo own = *b;
    own.bindingCount = 0, own.pBindings = all;
    for (uint32_t i = 0; i < b->bindingCount && i < 64; i++) {
        VkDescriptorSetLayoutBinding one = b->pBindings[i];
        if (!is_kept(one.binding)) continue;
        if (m.tries.uniform && (one.binding == 18 || one.binding == 19)) one.descriptorType = VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER;
        all[own.bindingCount++] = one;
    }
    return NEXT(vkCreateDescriptorSetLayout)(a, &own, c, d);
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateDescriptorSetLayout(VkDevice a, const VkDescriptorSetLayoutCreateInfo *b, const VkAllocationCallbacks *c, VkDescriptorSetLayout *d) {
    VkResult r = make_places(a, b, c, d);
    uint64_t samplers = 0;
    if (b->flags & VK_DESCRIPTOR_SET_LAYOUT_CREATE_PUSH_DESCRIPTOR_BIT_KHR)
        for (uint32_t i = 0; i < b->bindingCount; i++) if (b->pBindings[i].descriptorType == VK_DESCRIPTOR_TYPE_SAMPLER && b->pBindings[i].binding < 64) samplers |= (uint64_t)1 << b->pBindings[i].binding;
    if (!r && set_layout_count < COUNT(set_layouts)) set_layouts[set_layout_count++] = (Layout){ (uint64_t)*d, samplers };
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreatePipelineLayout(VkDevice a, const VkPipelineLayoutCreateInfo *b, const VkAllocationCallbacks *c, VkPipelineLayout *d) {
    VkResult r = NEXT(vkCreatePipelineLayout)(a, b, c, d);
    uint64_t samplers = 0;
    for (uint32_t i = 0; i < b->setLayoutCount; i++) samplers |= samplers_of(set_layouts, set_layout_count, (uint64_t)b->pSetLayouts[i]);
    if (!r && layout_count < COUNT(layouts)) layouts[layout_count++] = (Layout){ (uint64_t)*d, samplers };
    return r;
}

#ifdef __x86_64__
__attribute__((target("sse4.1"))) static uint64_t changed_bytes(char *now, char *old, uint64_t bytes) {
    uint64_t sent = 0, k = 0;
    if (((uintptr_t)now & 15) == 0)
        for (; k + 64 <= bytes; k += 64) {
            __m128i all[4];
            for (int i = 0; i < 4; i++) all[i] = _mm_stream_load_si128((__m128i *)(now + k) + i);
            if (!memcmp(all, old + k, 64)) continue;
            for (int i = 0; i < 4; i++) sent += memcmp(all + i, old + k + 16 * i, 16) ? 16 : 0;
            memcpy(old + k, all, 64);
        }
    for (; k + 16 <= bytes; k += 16) if (memcmp(now + k, old + k, 16)) memcpy(old + k, now + k, 16), sent += 16;
    return sent;
}
#else
static uint64_t changed_bytes(char *now, char *old, uint64_t bytes) {
    uint64_t sent = 0;
    for (uint64_t k = 0; k + 16 <= bytes; k += 16) if (memcmp(now + k, old + k, 16)) memcpy(old + k, now + k, 16), sent += 16;
    return sent;
}
#endif

static int by_size(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }
static double middle(double *all, uint64_t count) {
    if (!count) return 0;
    qsort(all, count, sizeof(double), by_size);
    return all[count / 2];
}

static void tell_parts(FILE *f) {
    uint32_t count = m.parted_count * (PARTS + 1), frames = m.count < MOST ? (uint32_t)m.count : MOST, seen = 0;
    uint64_t (*stamps)[2] = calloc(count + 1, sizeof *stamps);
    for (uint32_t i = 0; i < m.parted_count; i++) NEXT(vkGetQueryPoolResults)(m.device, m.part_stamps, m.parted[i].base, m.parted[i].count + 1, (m.parted[i].count + 1) * sizeof *stamps, stamps + m.parted[i].base, sizeof *stamps, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WITH_AVAILABILITY_BIT);
    uint64_t mask = m.bits >= 64 ? ~(uint64_t)0 : ((uint64_t)1 << m.bits) - 1;
    double (*all)[PARTS] = calloc(frames + 1, sizeof *all);
    char kinds[PARTS + 1] = "", last[PARTS + 1] = "";
    for (int round = 0; round < 2; round++)
        for (uint64_t i = frames; i-- > m.from_at;) {
            uint32_t n = 0;
            char own[PARTS + 1] = "";
            double took[PARTS] = { 0 };
            int is_whole = 1;
            for (int k = 0; k < 8; k++) {
                if (!m.sent_lists[i][k]) continue;
                Parted *p = &m.parted[m.sent_lists[i][k] - 1];
                for (uint32_t j = 1; j <= p->count && n < PARTS; j++) {
                    uint64_t (*s)[2] = stamps + p->base + j;
                    is_whole &= s[0][1] && s[-1][1];
                    own[n] = p->kinds[j - 1], took[n++] = (double)((s[0][0] & mask) - (s[-1][0] & mask)) * m.period / 1e3;
                }
            }
            if (!round) {
                if (!*kinds || strlen(own) == strlen(last)) strcpy(kinds, own);
                strcpy(last, own);
            } else if (is_whole && !strcmp(own, kinds)) memcpy(all[seen++], took, sizeof took);
        }
    fprintf(f, ",\"parts_seen\":%u", seen);
    double *one = calloc(seen + 1, 8);
    for (uint32_t k = 0; kinds[k] && seen; k++) {
        for (uint32_t i = 0; i < seen; i++) one[i] = all[i][k];
        fprintf(f, ",\"part_%c%c_%s\":%.2f", 'a' + k / 26, 'a' + k % 26, kinds[k] == 'k' ? "kernel" : kinds[k] == 'p' ? "pass" : "copy", middle(one, seen));
    }
}

static void tell(void) {
    if (m.is_told || !m.device) return;
    m.is_told = 1;
    uint64_t kept = m.count < MOST ? m.count : MOST, frames = m.frames ? (uint64_t)m.frames : kept;
    uint64_t each = (kept + frames / 2) / frames, skip = m.from_at;
    if (!each) each = 1;
    uint64_t (*stamps)[2] = calloc(2 * kept + 1, sizeof *stamps);
    if (m.period > 0 && kept) NEXT(vkGetQueryPoolResults)(m.device, m.stamps, 0, (uint32_t)(2 * kept), 2 * kept * sizeof *stamps, stamps, sizeof *stamps, VK_QUERY_RESULT_64_BIT | VK_QUERY_RESULT_WITH_AVAILABILITY_BIT);
    uint64_t mask = m.bits >= 64 ? ~(uint64_t)0 : ((uint64_t)1 << m.bits) - 1;
    double *work = calloc(kept + 1, 8), *submit = calloc(kept + 1, 8), *wait = calloc(kept + 1, 8), *card = calloc(kept + 1, 8);
    uint64_t groups = 0, stamped = 0;
    for (uint64_t i = skip; i + each <= kept; i += each, groups++) {
        double busy = 0;
        int is_whole = 1;
        for (uint64_t k = i; k < i + each; k++) {
            work[groups] += m.rows[k].work, submit[groups] += m.rows[k].submit, wait[groups] += m.rows[k].wait;
            uint64_t a = stamps[2 * k][0] & mask, b = stamps[2 * k + 1][0] & mask, before = k ? stamps[2 * k - 1][0] & mask : 0;
            if (!stamps[2 * k][1] || !stamps[2 * k + 1][1]) is_whole = 0;
            if (before > a) a = before;
            if (b > a) busy += (double)(b - a) * m.period / 1e3;
        }
        if (is_whole) card[stamped++] = busy;
    }
    double per = m.count > skip ? (double)(m.count - skip) / (double)each : 1;
    const char *file = getenv("MEASURE");
    FILE *f = file && *file ? fopen(file, "a") : stderr;
    if (!f) f = stderr;
    fprintf(f, "{\"card\":\"%s\",\"submits\":%llu,\"per_frame\":%llu,\"measured\":%llu,\"work_us\":%.2f,\"submit_us\":%.2f,\"wait_us\":%.2f,\"process_us\":%.2f,\"card_us\":%.2f,\"frame_us\":%.2f,\"near_bytes\":%llu,\"far_bytes\":%llu,\"allocations\":%llu,\"resident_bytes\":%llu,\"other_threads\":%llu",
        m.name, (unsigned long long)m.count, (unsigned long long)each, (unsigned long long)groups, middle(work, groups), middle(submit, groups), middle(wait, groups), (m.process_to - m.process_from) / per, middle(card, stamped), (m.wall_to - m.wall_from) / per,
        (unsigned long long)m.near_peak, (unsigned long long)m.far_peak, (unsigned long long)m.allocations, (unsigned long long)resident(), (unsigned long long)m.others);
    if (m.counts) {
#define SAY(x) fprintf(f, ",\"" #x "\":%.2f,\"" #x "_ticks\":%.0f", (double)(n.x - n_from.x) / per, (double)(n.t_##x - n_from.t_##x) / per);
        SAY(binds_pipeline) SAY(binds_places) SAY(pushes) SAY(binds_indices) SAY(barriers) SAY(passes) SAY(draws) SAY(dispatches) SAY(copies) SAY(begins) SAY(ends) SAY(resets) SAY(fences) SAY(creates) SAY(others)
        fprintf(f, ",\"sent_bytes\":%.0f,\"unpushed_samplers\":%llu", (double)m.sent / per, (unsigned long long)unpushed_samplers);
    }
    if (m.swap) fprintf(f, ",\"swapped\":%u", m.swapped);
    if (m.part_stamps) tell_parts(f);
    fprintf(f, "}\n");
    if (f != stderr) fclose(f);
}

static void before_submit(void) {
    double t = now();
    if (m.count == 0) {
#ifdef _WIN32
        m.thread = GetCurrentThreadId();
#else
        m.thread = pthread_self();
#endif
        m.from_at = m.frames ? (uint64_t)m.frames / 5 + 2 : 2;
        m.last = t;
    }
#ifdef _WIN32
    if (m.thread != GetCurrentThreadId()) m.others++;
#else
    if (!pthread_equal(m.thread, pthread_self())) m.others++;
#endif
    if (m.count == m.from_at) m.process_from = whole(), m.wall_from = wall(), n_from = n, m.sent = 0;
    if (m.count < MOST) m.rows[m.count] = (Row){ t - m.last - m.waited, 0, m.waited };
    if (!m.counts) return;
    for (uint32_t i = 0; i < m.room_count; i++) {
        Room *r = &m.rooms[i];
        if (!r->own || !r->at) continue;
        m.sent += changed_bytes(r->at, r->old, r->mapped);
    }
}

static void after_submit(double from) {
    double t = now();
    if (m.count < MOST) m.rows[m.count].submit = t - from;
    m.count++;
    m.process_to = whole();
    m.wall_to = wall();
    m.waited = 0;
    m.last = now();
}

static VkCommandBuffer lead_of(VkCommandBuffer own, int copies) {
    for (uint32_t i = 0; m.tries.split && m.begins && i < COUNT(m.splits); i++) {
        if (m.splits[i].own && m.splits[i].own != own) continue;
        if (m.splits[i].is_past || (!copies && m.splits[i].has_copied)) return own;
        m.splits[i].own = own, m.splits[i].has_copied |= copies;
        if (!m.splits[i].is_begun) m.begins(m.splits[i].lead, &(VkCommandBufferBeginInfo){ VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO }), m.splits[i].is_begun = 1;
        return m.splits[i].lead;
    }
    return own;
}

static void works(VkCommandBuffer own) {
    for (uint32_t i = 0; m.tries.split && m.begins && i < COUNT(m.splits); i++) {
        if (m.splits[i].own && m.splits[i].own != own) continue;
        m.splits[i].own = own, m.splits[i].is_past = 1;
        return;
    }
}

static int is_stamped(void) { return m.period > 0 && m.count < MOST; }

static VKAPI_ATTR VkResult VKAPI_CALL m_vkQueueSubmit(VkQueue queue, uint32_t count, const VkSubmitInfo *all, VkFence fence) {
    before_submit();
    VkSubmitInfo own[8];
    VkCommandBuffer first[64], last[64];
    const VkSubmitInfo *given = all;
    if (is_stamped() && count && count <= 8 && all[0].commandBufferCount < 62 && all[count - 1].commandBufferCount < 62) {
        memcpy(own, all, count * sizeof *all);
        first[0] = m.lists[2 * m.count];
        memcpy(first + 1, own[0].pCommandBuffers, own[0].commandBufferCount * sizeof *first);
        own[0].pCommandBuffers = first, own[0].commandBufferCount++;
        VkSubmitInfo *end = &own[count - 1];
        memcpy(last, end->pCommandBuffers, end->commandBufferCount * sizeof *last);
        last[end->commandBufferCount++] = m.lists[2 * m.count + 1];
        end->pCommandBuffers = last;
        given = own;
    }
    if (m.alone && count && count <= 8) {
        memcpy(own, all, count * sizeof *all);
        for (uint32_t i = 0; i < count; i++) own[i].commandBufferCount = 0;
        given = own;
    }
    if (count == 1) for (uint32_t i = 0; i < all[0].commandBufferCount; i++) send_parts(i, 8, all[0].pCommandBuffers[i]);
    double t = now();
    VkResult r = NEXT(vkQueueSubmit)(queue, count, given, fence);
    after_submit(t);
    return r;
}

static VkResult submit2(PFN_vkQueueSubmit2 to, VkQueue queue, uint32_t count, const VkSubmitInfo2 *all, VkFence fence) {
    VkSubmitInfo2 split;
    VkCommandBufferSubmitInfo both[2];
    if (m.tries.split && count == 1 && all[0].commandBufferInfoCount == 1)
        for (uint32_t i = 0; i < COUNT(m.splits); i++) {
            if (m.splits[i].own != all[0].pCommandBufferInfos[0].commandBuffer) continue;
            m.splits[i].is_past = 0;
            if (!m.splits[i].is_begun) continue;
            m.ends(m.splits[i].lead);
            m.splits[i].is_begun = m.splits[i].has_copied = 0;
            both[0] = both[1] = all[0].pCommandBufferInfos[0], both[0].commandBuffer = m.splits[i].lead;
            split = all[0], split.commandBufferInfoCount = 2, split.pCommandBufferInfos = both, all = &split;
        }
    before_submit();
    VkSubmitInfo2 own[8];
    VkCommandBufferSubmitInfo first[64], last[64];
    const VkSubmitInfo2 *given = all;
    if (is_stamped() && count && count <= 8 && all[0].commandBufferInfoCount < 62 && all[count - 1].commandBufferInfoCount < 62) {
        memcpy(own, all, count * sizeof *all);
        first[0] = (VkCommandBufferSubmitInfo){ VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = m.lists[2 * m.count] };
        memcpy(first + 1, own[0].pCommandBufferInfos, own[0].commandBufferInfoCount * sizeof *first);
        own[0].pCommandBufferInfos = first, own[0].commandBufferInfoCount++;
        VkSubmitInfo2 *end = &own[count - 1];
        memcpy(last, end->pCommandBufferInfos, end->commandBufferInfoCount * sizeof *last);
        last[end->commandBufferInfoCount++] = (VkCommandBufferSubmitInfo){ VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = m.lists[2 * m.count + 1] };
        end->pCommandBufferInfos = last;
        given = own;
    }
    if (m.alone && count && count <= 8) {
        memcpy(own, all, count * sizeof *all);
        for (uint32_t i = 0; i < count; i++) own[i].commandBufferInfoCount = 0;
        given = own;
    }
    if (count == 1) for (uint32_t i = 0; i < all[0].commandBufferInfoCount; i++) send_parts(i, 8, all[0].pCommandBufferInfos[i].commandBuffer);
    double t = now();
    VkResult r = to(queue, count, given, fence);
    after_submit(t);
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkQueueSubmit2(VkQueue q, uint32_t c, const VkSubmitInfo2 *a, VkFence f) { return submit2(NEXT(vkQueueSubmit2), q, c, a, f); }
static VKAPI_ATTR VkResult VKAPI_CALL m_vkQueueSubmit2KHR(VkQueue q, uint32_t c, const VkSubmitInfo2 *a, VkFence f) { return submit2(NEXT(vkQueueSubmit2KHR), q, c, a, f); }

#define WAITS(call) double t = now(); VkResult r = call; m.waited += now() - t; return r;
static VKAPI_ATTR VkResult VKAPI_CALL m_vkWaitForFences(VkDevice a, uint32_t b, const VkFence *c, VkBool32 d, uint64_t e) { WAITS(NEXT(vkWaitForFences)(a, b, c, d, e)) }
static VKAPI_ATTR VkResult VKAPI_CALL m_vkWaitSemaphores(VkDevice a, const VkSemaphoreWaitInfo *b, uint64_t c) { WAITS(NEXT(vkWaitSemaphores)(a, b, c)) }
static VKAPI_ATTR VkResult VKAPI_CALL m_vkWaitSemaphoresKHR(VkDevice a, const VkSemaphoreWaitInfo *b, uint64_t c) { WAITS(NEXT(vkWaitSemaphoresKHR)(a, b, c)) }
static VKAPI_ATTR VkResult VKAPI_CALL m_vkDeviceWaitIdle(VkDevice a) { WAITS(NEXT(vkDeviceWaitIdle)(a)) }
static VKAPI_ATTR VkResult VKAPI_CALL m_vkQueueWaitIdle(VkQueue a) { WAITS(NEXT(vkQueueWaitIdle)(a)) }

static Room *room_of(VkDeviceMemory own) {
    for (uint32_t i = 0; i < m.room_count; i++) if (m.rooms[i].own == own) return &m.rooms[i];
    return NULL;
}
static int is_near(uint32_t kind) { return m.memory.memoryTypes[kind].propertyFlags & VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT; }

static VKAPI_ATTR VkResult VKAPI_CALL m_vkAllocateMemory(VkDevice a, const VkMemoryAllocateInfo *b, const VkAllocationCallbacks *c, VkDeviceMemory *d) {
    VkMemoryAllocateInfo own = *b;
    VkMemoryPropertyFlags has = m.memory.memoryTypes[own.memoryTypeIndex].propertyFlags;
    if (m.tries.near && !(has & (VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT | VK_MEMORY_PROPERTY_HOST_CACHED_BIT)) && has & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT && m.kind_near >= 0) own.memoryTypeIndex = (uint32_t)m.kind_near;
    b = &own;
    VkResult r = NEXT(vkAllocateMemory)(a, b, c, d);
    if (r) return r;
    m.allocations++;
    Room *s = room_of(VK_NULL_HANDLE);
    if (!s && m.room_count < ROOMS) s = &m.rooms[m.room_count++];
    if (s) *s = (Room){ *d, b->allocationSize, b->memoryTypeIndex };
    uint64_t *all = is_near(b->memoryTypeIndex) ? &m.near : &m.far, *peak = is_near(b->memoryTypeIndex) ? &m.near_peak : &m.far_peak;
    *all += b->allocationSize;
    if (*all > *peak) *peak = *all;
    return r;
}
static VKAPI_ATTR void VKAPI_CALL m_vkFreeMemory(VkDevice a, VkDeviceMemory b, const VkAllocationCallbacks *c) {
    Room *r = b ? room_of(b) : NULL;
    if (r) *(is_near(r->kind) ? &m.near : &m.far) -= r->bytes, free(r->old), *r = (Room){ 0 };
    NEXT(vkFreeMemory)(a, b, c);
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkMapMemory(VkDevice a, VkDeviceMemory b, VkDeviceSize c, VkDeviceSize d, VkMemoryMapFlags e, void **f) {
    VkResult r = NEXT(vkMapMemory)(a, b, c, d, e, f);
    Room *s = room_of(b);
    if (!r && s && m.counts) {
        s->mapped = d == VK_WHOLE_SIZE ? s->bytes - c : d;
        free(s->old);
        s->at = *f, s->old = calloc(s->mapped, 1);
        if (!s->old) s->at = NULL;
        else changed_bytes(s->at, s->old, s->mapped);
    }
    return r;
}
static VKAPI_ATTR void VKAPI_CALL m_vkUnmapMemory(VkDevice a, VkDeviceMemory b) {
    Room *s = room_of(b);
    if (s) free(s->old), s->at = s->old = NULL;
    NEXT(vkUnmapMemory)(a, b);
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateShaderModule(VkDevice a, const VkShaderModuleCreateInfo *b, const VkAllocationCallbacks *c, VkShaderModule *d) {
    uint64_t mark = 14695981039346656037u;
    for (size_t i = 0; i < b->codeSize; i++) mark = (mark ^ ((const unsigned char *)b->pCode)[i]) * 1099511628211u;
    char file[600];
    if (m.code) {
        snprintf(file, sizeof file, "%s/%016llx.spv", m.code, (unsigned long long)mark);
        FILE *f = fopen(file, "wb");
        if (f) fwrite(b->pCode, 1, b->codeSize, f), fclose(f);
    }
    if (!m.swap) return NEXT(vkCreateShaderModule)(a, b, c, d);
    snprintf(file, sizeof file, "%s/%016llx.spv", m.swap, (unsigned long long)mark);
    FILE *f = fopen(file, "rb");
    if (!f) return NEXT(vkCreateShaderModule)(a, b, c, d);
    static uint32_t words[1 << 16];
    VkShaderModuleCreateInfo own = *b;
    own.codeSize = fread(words, 1, sizeof words, f), own.pCode = words;
    fclose(f);
    m.swapped++;
    return NEXT(vkCreateShaderModule)(a, &own, c, d);
}
static VKAPI_ATTR VkResult VKAPI_CALL t_vkCreateImage(VkDevice a, const VkImageCreateInfo *b, const VkAllocationCallbacks *c, VkImage *d) {
    VkImageCreateInfo own = *b;
    if (m.tries.usage) {
        int is_square = own.extent.width == own.extent.height;
        if (own.usage & VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT) own.usage &= is_square ? VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT | VK_IMAGE_USAGE_SAMPLED_BIT : VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT;
        else if (own.usage & VK_IMAGE_USAGE_STORAGE_BIT) own.usage &= ~VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT;
        else own.usage &= ~(is_square ? VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT : VK_IMAGE_USAGE_SAMPLED_BIT);
    }
    return NEXT(vkCreateImage)(a, &own, c, d);
}

static VKAPI_ATTR VkResult VKAPI_CALL t_vkCreateBuffer(VkDevice a, const VkBufferCreateInfo *b, const VkAllocationCallbacks *c, VkBuffer *d) {
    VkBufferCreateInfo own = *b;
    if (m.tries.uniform) own.usage |= VK_BUFFER_USAGE_UNIFORM_BUFFER_BIT;
    return is_wrapped() ? m_vkCreateBuffer(a, &own, c, d) : NEXT(vkCreateBuffer)(a, &own, c, d);
}

static VKAPI_ATTR void VKAPI_CALL t_vkCmdCopyBuffer(VkCommandBuffer a, VkBuffer b, VkBuffer c, uint32_t d, const VkBufferCopy *e) {
    a = lead_of(a, 1);
    if (is_wrapped()) m_vkCmdCopyBuffer(a, b, c, d, e);
    else NEXT(vkCmdCopyBuffer)(a, b, c, d, e);
}

static VKAPI_ATTR void VKAPI_CALL t_vkCmdPipelineBarrier2(VkCommandBuffer a, const VkDependencyInfo *b) {
    a = lead_of(a, 0);
    VkMemoryBarrier2 all[16];
    VkDependencyInfo own = *b;
    if (b->memoryBarrierCount <= 16) {
        own.memoryBarrierCount = 0, own.pMemoryBarriers = all;
        for (uint32_t i = 0; i < b->memoryBarrierCount; i++) {
            VkMemoryBarrier2 one = b->pMemoryBarriers[i];
            if (m.tries.host && one.dstStageMask == VK_PIPELINE_STAGE_2_HOST_BIT && !(one.srcStageMask & VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT)) {
                if (one.srcStageMask != VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT) continue;
            }
            if (m.tries.index) one.dstStageMask &= ~VK_PIPELINE_STAGE_2_VERTEX_INPUT_BIT & ~VK_PIPELINE_STAGE_2_INDEX_INPUT_BIT, one.dstAccessMask &= ~VK_ACCESS_2_INDEX_READ_BIT, one.srcStageMask &= ~VK_PIPELINE_STAGE_2_INDEX_INPUT_BIT;
            if (m.tries.indirect) one.dstStageMask &= ~VK_PIPELINE_STAGE_2_DRAW_INDIRECT_BIT, one.dstAccessMask &= ~VK_ACCESS_2_INDIRECT_COMMAND_READ_BIT, one.srcStageMask &= ~VK_PIPELINE_STAGE_2_DRAW_INDIRECT_BIT;
            all[own.memoryBarrierCount++] = one;
        }
    }
    if (!own.memoryBarrierCount && !own.imageMemoryBarrierCount && !own.bufferMemoryBarrierCount) return;
    if (is_wrapped()) m_vkCmdPipelineBarrier2(a, &own);
    else NEXT(vkCmdPipelineBarrier2)(a, &own);
}

static VKAPI_ATTR void VKAPI_CALL t_vkCmdPushDescriptorSetKHR(VkCommandBuffer a, VkPipelineBindPoint b, VkPipelineLayout c, uint32_t d, uint32_t e, const VkWriteDescriptorSet *f) {
    VkWriteDescriptorSet all[32];
    uint32_t count = 0;
    for (uint32_t i = 0; i < e && count < 32; i++) {
        if (!is_kept(f[i].dstBinding)) continue;
        all[count] = f[i];
        if (m.tries.uniform && (f[i].dstBinding == 18 || f[i].dstBinding == 19)) all[count].descriptorType = VK_DESCRIPTOR_TYPE_UNIFORM_BUFFER;
        count++;
    }
    if (!count) return;
    if (is_wrapped()) m_vkCmdPushDescriptorSetKHR(a, b, c, d, count, all);
    else NEXT(vkCmdPushDescriptorSetKHR)(a, b, c, d, count, all);
}

#define X(name, takes, gives) static VKAPI_ATTR void VKAPI_CALL t_##name takes { works(a); if (is_wrapped()) m_##name gives; else NEXT(name) gives; }
X(vkCmdBeginRendering, (VkCommandBuffer a, const VkRenderingInfo *b), (a, b))
X(vkCmdDispatch, (VkCommandBuffer a, uint32_t b, uint32_t c, uint32_t d), (a, b, c, d))
X(vkCmdDispatchIndirect, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c), (a, b, c))
X(vkCmdFillBuffer, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, VkDeviceSize d, uint32_t e), (a, b, c, d, e))
X(vkCmdUpdateBuffer, (VkCommandBuffer a, VkBuffer b, VkDeviceSize c, VkDeviceSize d, const void *e), (a, b, c, d, e))
#undef X

static void read_tries(const char *all) {
    m.tries.near = strstr(all, "near") != NULL, m.tries.host = strstr(all, "host") != NULL, m.tries.usage = strstr(all, "usage") != NULL;
    m.tries.index = strstr(all, "index") != NULL, m.tries.indirect = strstr(all, "indirect") != NULL, m.tries.uniform = strstr(all, "uniform") != NULL, m.tries.split = strstr(all, "split") != NULL;
    const char *places = strstr(all, "places=");
    if (places) m.tries.places = (uint32_t)strtoul(places + 7, NULL, 16);
}

static VKAPI_ATTR void VKAPI_CALL m_vkDestroyDevice(VkDevice a, const VkAllocationCallbacks *b) {
    if (a && a == m.device) {
        NEXT(vkDeviceWaitIdle)(a);
        tell();
        if (m.stamps) ((PFN_vkDestroyQueryPool)m.of_device(a, "vkDestroyQueryPool"))(a, m.stamps, NULL);
        if (m.part_stamps) ((PFN_vkDestroyQueryPool)m.of_device(a, "vkDestroyQueryPool"))(a, m.part_stamps, NULL);
        if (m.pool) ((PFN_vkDestroyCommandPool)m.of_device(a, "vkDestroyCommandPool"))(a, m.pool, NULL);
        m.device = NULL;
    }
    NEXT(vkDestroyDevice)(a, b);
}

static void ready(void) {
#define GET(name) PFN_##name name##_ = (PFN_##name)m.of_device(m.device, #name)
    GET(vkCreateQueryPool); GET(vkCreateCommandPool); GET(vkAllocateCommandBuffers); GET(vkBeginCommandBuffer); GET(vkEndCommandBuffer);
    VkQueryPoolCreateInfo q = { VK_STRUCTURE_TYPE_QUERY_POOL_CREATE_INFO, .queryType = VK_QUERY_TYPE_TIMESTAMP, .queryCount = 2 * MOST };
    VkCommandPoolCreateInfo p = { VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = m.family };
    if (vkCreateQueryPool_(m.device, &q, NULL, &m.stamps) || vkCreateCommandPool_(m.device, &p, NULL, &m.pool)) { m.period = 0; return; }
    if (m.parts) {
        q.queryCount = LISTS * (PARTS + 1);
        if (vkCreateQueryPool_(m.device, &q, NULL, &m.part_stamps)) m.part_stamps = NULL;
    }
    if (m.tries.split) {
        VkCommandPool leads;
        p.flags = VK_COMMAND_POOL_CREATE_RESET_COMMAND_BUFFER_BIT;
        if (vkCreateCommandPool_(m.device, &p, NULL, &leads)) { m.tries.split = 0; return; }
        m.begins = vkBeginCommandBuffer_, m.ends = vkEndCommandBuffer_;
        for (uint32_t i = 0; i < COUNT(m.splits); i++) {
            vkAllocateCommandBuffers_(m.device, &(VkCommandBufferAllocateInfo){ VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = leads, .commandBufferCount = 1 }, &m.splits[i].lead);
            m.load(m.device, m.splits[i].lead);
        }
    }
    VkCommandBufferAllocateInfo l = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = m.pool, .commandBufferCount = 2 * MOST };
    if (vkAllocateCommandBuffers_(m.device, &l, m.lists)) { m.period = 0; return; }
    VkCommandBufferBeginInfo b = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO };
    for (uint32_t i = 0; i < 2 * MOST; i++) {
        m.load(m.device, m.lists[i]);
        vkBeginCommandBuffer_(m.lists[i], &b);
        if (i % 2 == 0) NEXT(vkCmdResetQueryPool)(m.lists[i], m.stamps, i, 2);
        NEXT(vkCmdWriteTimestamp)(m.lists[i], i % 2 ? VK_PIPELINE_STAGE_BOTTOM_OF_PIPE_BIT : VK_PIPELINE_STAGE_TOP_OF_PIPE_BIT, m.stamps, i);
        vkEndCommandBuffer_(m.lists[i]);
    }
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateInstance(const VkInstanceCreateInfo *plan, const VkAllocationCallbacks *a, VkInstance *made) {
    VkLayerInstanceCreateInfo *link = (void *)plan->pNext;
    while (link && !(link->sType == VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO && link->function == VK_LAYER_LINK_INFO)) link = (void *)link->pNext;
    if (!link) return VK_ERROR_INITIALIZATION_FAILED;
    PFN_vkGetInstanceProcAddr next = link->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    link->u.pLayerInfo = link->u.pLayerInfo->pNext;
    VkResult r = ((PFN_vkCreateInstance)next(NULL, "vkCreateInstance"))(plan, a, made);
    if (r) return r;
    m.of_instance = next, m.instance = *made;
    m.counts = getenv("MEASURE_COUNTS") != NULL;
    m.alone = getenv("MEASURE_ALONE") != NULL;
    m.parts = getenv("MEASURE_PARTS") != NULL;
    if (getenv("MEASURE_TRY")) read_tries(getenv("MEASURE_TRY"));
    m.code = getenv("MEASURE_CODE"), m.swap = getenv("MEASURE_SWAP");
    m.frames = getenv("MEASURE_FRAMES") ? atoi(getenv("MEASURE_FRAMES")) : 0;
    set_rate();
    return r;
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateDevice(VkPhysicalDevice physical, const VkDeviceCreateInfo *plan, const VkAllocationCallbacks *a, VkDevice *made) {
    VkLayerDeviceCreateInfo *link = (void *)plan->pNext, *load = (void *)plan->pNext;
    while (link && !(link->sType == VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO && link->function == VK_LAYER_LINK_INFO)) link = (void *)link->pNext;
    while (load && !(load->sType == VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO && load->function == VK_LOADER_DATA_CALLBACK)) load = (void *)load->pNext;
    if (!link || !load) return VK_ERROR_INITIALIZATION_FAILED;
    PFN_vkGetInstanceProcAddr next = link->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    PFN_vkGetDeviceProcAddr of_device = link->u.pLayerInfo->pfnNextGetDeviceProcAddr;
    link->u.pLayerInfo = link->u.pLayerInfo->pNext;
    VkDeviceCreateInfo own = *plan;
    VkPhysicalDeviceScalarBlockLayoutFeatures scalar = { VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_SCALAR_BLOCK_LAYOUT_FEATURES, (void *)plan->pNext, 1 };
    if (m.tries.uniform) own.pNext = &scalar;
    VkResult r = ((PFN_vkCreateDevice)next(m.instance, "vkCreateDevice"))(physical, &own, a, made);
    if (r || m.device) return r;
    m.of_device = of_device, m.device = *made, m.physical = physical, m.load = load->u.pfnSetDeviceLoaderData;
    m.family = plan->pQueueCreateInfos[0].queueFamilyIndex;
#define X(name) next_##name = of_device(*made, #name);
    CALLS(X) X(vkCreateImage)
    X(vkCmdResetQueryPool) X(vkCmdWriteTimestamp) X(vkGetQueryPoolResults)
#undef X
#define X(name, group, takes, gives) next_##name = of_device(*made, #name);
    PLAIN(X) KEEPING(X)
#undef X
    VkPhysicalDeviceProperties about;
    ((PFN_vkGetPhysicalDeviceProperties)next(m.instance, "vkGetPhysicalDeviceProperties"))(physical, &about);
    ((PFN_vkGetPhysicalDeviceMemoryProperties)next(m.instance, "vkGetPhysicalDeviceMemoryProperties"))(physical, &m.memory);
    m.kind_near = -1;
    for (uint32_t i = m.memory.memoryTypeCount; i-- > 0;) if ((m.memory.memoryTypes[i].propertyFlags & 7) == 7) m.kind_near = (int)i;
    VkQueueFamilyProperties families[16];
    uint32_t count = 16;
    ((PFN_vkGetPhysicalDeviceQueueFamilyProperties)next(m.instance, "vkGetPhysicalDeviceQueueFamilyProperties"))(physical, &count, families);
    m.bits = families[m.family].timestampValidBits;
    m.period = m.bits && !m.alone ? about.limits.timestampPeriod : 0;
    snprintf(m.name, sizeof m.name, "%s", about.deviceName);
    if (m.period > 0) ready();
#ifndef _WIN32
    atexit(tell);
#endif
    return r;
}

static PFN_vkVoidFunction ours(const char *name) {
#define X(n) if (getenv("MEASURE_TRY") && !strcmp(name, #n)) return (PFN_vkVoidFunction)t_##n;
    TRIES(X)
#undef X
#define X(n) if (!strcmp(name, #n)) return (PFN_vkVoidFunction)m_##n;
    CALLS(X)
#undef X
#define X(n, group, takes, gives) if (!strcmp(name, #n)) return (PFN_vkVoidFunction)m_##n;
    if (m.counts || m.alone || m.parts) { PLAIN(X) KEEPING(X) }
#undef X
    return NULL;
}

OUT VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL measure_of_device(VkDevice d, const char *name) {
    if (!strcmp(name, "vkGetDeviceProcAddr")) return (PFN_vkVoidFunction)measure_of_device;
    PFN_vkVoidFunction next = m.of_device(d, name), own = next && d == m.device ? ours(name) : NULL;
    return own ? own : next;
}
OUT VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL measure_of_instance(VkInstance i, const char *name) {
    if (!strcmp(name, "vkGetInstanceProcAddr")) return (PFN_vkVoidFunction)measure_of_instance;
    if (!strcmp(name, "vkGetDeviceProcAddr")) return (PFN_vkVoidFunction)measure_of_device;
    if (!strcmp(name, "vkCreateInstance")) return (PFN_vkVoidFunction)m_vkCreateInstance;
    if (!strcmp(name, "vkCreateDevice")) return (PFN_vkVoidFunction)m_vkCreateDevice;
    if (!m.of_instance) return NULL;
    PFN_vkVoidFunction next = m.of_instance(i, name), own = next ? ours(name) : NULL;
    return own ? own : next;
}
OUT VKAPI_ATTR VkResult VKAPI_CALL vkNegotiateLoaderLayerInterfaceVersion(VkNegotiateLayerInterface *v) {
    v->loaderLayerInterfaceVersion = 2;
    v->pfnGetInstanceProcAddr = measure_of_instance, v->pfnGetDeviceProcAddr = measure_of_device, v->pfnGetPhysicalDeviceProcAddr = NULL;
    return VK_SUCCESS;
}
