#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <vulkan/vulkan.h>
#include <vulkan/vk_layer.h>

#define OUT __attribute__((visibility("default")))
#define COUNT(a) (sizeof(a) / sizeof(*(a)))
#define BUFFERS 7
#define LEAST(X) X(vkCreateShaderModule) X(vkCreateComputePipelines) X(vkDestroyBuffer) X(vkBeginCommandBuffer) X(vkCmdBindPipeline) X(vkCmdPushDescriptorSetKHR) X(vkCmdDispatch) X(vkCmdPipelineBarrier2) X(vkCmdCopyBuffer) X(vkCmdCopyBufferToImage) X(vkCmdCopyImageToBuffer) X(vkCmdFillBuffer) X(vkQueueSubmit2) X(vkWaitForFences) X(vkGetFenceStatus) X(vkDeviceWaitIdle) X(vkDestroyDevice)

enum { KERNEL, COPY, SIDES };
static const char *const NAMES[SIDES] = { "a kernel", "a copy" };
static const uint64_t STAGES[SIDES] = { VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_PIPELINE_STAGE_2_COPY_BIT | VK_PIPELINE_STAGE_2_CLEAR_BIT };
static const uint64_t WRITES[SIDES] = { VK_ACCESS_2_SHADER_WRITE_BIT | VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT };
static const uint64_t READS[SIDES] = { VK_ACCESS_2_SHADER_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_READ_BIT | VK_ACCESS_2_MEMORY_READ_BIT, VK_ACCESS_2_TRANSFER_READ_BIT | VK_ACCESS_2_MEMORY_READ_BIT };

typedef struct { uint32_t reads, writes; } Uses;
typedef struct { uint64_t own; Uses uses; } Known;
typedef struct { Known *all; uint32_t count, room; } Table;
#define PARTS 32
typedef struct { uint64_t from, to; } Part;
typedef struct { uint64_t buffer; Part part; int is_barrier, side; uint32_t reads, writes, step; VkMemoryBarrier2 wait; } Act;
typedef struct { VkCommandBuffer own; uint64_t kernel, held[BUFFERS]; Act *all; uint32_t count, room; } List;
typedef struct { uint64_t own, wrote, read[SIDES], reached, ordered[SIDES]; int writer; uint32_t shown, seen, count; Part parts[PARTS]; } Buffer;
typedef struct { VkFence own; uint64_t serial; } Sent;

static PFN_vkGetInstanceProcAddr of_instance;
static PFN_vkGetDeviceProcAddr of_device;
static VkInstance instance;
static VkDevice device;
static Table modules, kernels;
static List lists[256];
static Buffer *buffers;
static Sent sent[256];
static uint32_t list_count, buffer_count, buffer_room, step;
static uint64_t serial, done, runs, copies, waits, missing;

#define X(name) static PFN_##name next_##name;
LEAST(X)
#undef X

static void keep(Table *t, uint64_t own, Uses uses) {
    if (t->count == t->room) t->all = realloc(t->all, (t->room = t->room * 2 + 64) * sizeof(Known));
    t->all[t->count++] = (Known){ own, uses };
}
static Uses kept(const Table *t, uint64_t own) {
    for (uint32_t i = t->count; i--;) if (t->all[i].own == own) return t->all[i].uses;
    return (Uses){ 0, 0 };
}

static Uses uses_of(const uint32_t *words, size_t count) {
    uint32_t bound = words[3], *root = calloc(bound, 4), *place = calloc(bound, 4);
    Uses uses = { 0, 0 };
    for (size_t at = 5; at < count; at += words[at] >> 16) {
        const uint32_t *w = words + at;
        uint32_t op = w[0] & 0xffff, reads = 0, writes = 0;
        if (op == 71 && w[2] == 33) place[w[1]] = w[3] + 1;
        if (op == 59) root[w[2]] = w[2];
        if (op == 65 || op == 66 || op == 83) root[w[2]] = root[w[3]];
        if (op == 61 || op == 227) reads = w[3];
        if (op == 62 || op == 228) writes = w[1];
        if (op == 63) writes = w[1], reads = w[2];
        if ((op >= 229 && op <= 242) || op == 5614 || op == 5615 || op == 6035) reads = writes = w[3];
        if (reads && root[reads] && place[root[reads]] - 1 < BUFFERS) uses.reads |= 1u << (place[root[reads]] - 1);
        if (writes && root[writes] && place[root[writes]] - 1 < BUFFERS) uses.writes |= 1u << (place[root[writes]] - 1);
    }
    free(root), free(place);
    return uses;
}

static List *list_of(VkCommandBuffer own) {
    for (uint32_t i = 0; i < list_count; i++) if (lists[i].own == own) return &lists[i];
    if (list_count == COUNT(lists)) fprintf(stderr, "waits.c: too many lists\n"), abort();
    lists[list_count].own = own;
    return &lists[list_count++];
}
static void add(VkCommandBuffer own, Act act) {
    List *l = list_of(own);
    if (l->count == l->room) l->all = realloc(l->all, (l->room = l->room * 2 + 64) * sizeof(Act));
    l->all[l->count++] = act;
}
static Buffer *buffer_of(uint64_t own) {
    for (uint32_t i = 0; i < buffer_count; i++) if (buffers[i].own == own) return &buffers[i];
    if (buffer_count == buffer_room) buffers = realloc(buffers, (buffer_room = buffer_room * 2 + 64) * sizeof(Buffer));
    buffers[buffer_count] = (Buffer){ .own = own };
    return &buffers[buffer_count++];
}

static uint64_t all_of(uint64_t stages) {
    const uint64_t copies = VK_PIPELINE_STAGE_2_COPY_BIT | VK_PIPELINE_STAGE_2_CLEAR_BIT | VK_PIPELINE_STAGE_2_BLIT_BIT | VK_PIPELINE_STAGE_2_RESOLVE_BIT;
    if (stages & VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT) return ~(uint64_t)0;
    return stages & VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT ? stages | copies : stages;
}
static void wait_for(VkMemoryBarrier2 w) {
    uint64_t from = all_of(w.srcStageMask), to = all_of(w.dstStageMask);
    for (uint32_t i = 0; i < buffer_count; i++) {
        Buffer *b = &buffers[i];
        for (int s = 0; s < SIDES; s++) if (from & (STAGES[s] | b->ordered[s])) b->ordered[s] |= to;
        if (!(b->wrote && from & STAGES[b->writer] && w.srcAccessMask & WRITES[b->writer]) && !(from & b->reached)) continue;
        b->reached |= to;
        for (int s = 0; s < SIDES; s++) {
            if (to & STAGES[s] && w.dstAccessMask & READS[s]) b->seen |= 1u << s;
            if (to & STAGES[s] && w.dstAccessMask & WRITES[s]) b->shown |= 1u << s;
        }
    }
}
static void missed(const Act *a, const char *did, const char *what, int before) {
    if (missing++ > 7) return;
    fprintf(stderr, "waits.c: list %llu, step %u: %s %s a buffer and does not wait for %s that %s it\n", (unsigned long long)serial, a->step, NAMES[a->side], did, NAMES[before], what);
}
static int is_beside(const Buffer *b, Part part) {
    for (uint32_t i = 0; i < b->count; i++) if (part.from < b->parts[i].to && b->parts[i].from < part.to) return 0;
    return b->count < PARTS;
}
static void check(const Act *a) {
    Buffer *b = buffer_of(a->buffer);
    if (b->wrote > done && a->reads && !(b->seen >> a->side & 1)) missed(a, "reads", "wrote", b->writer);
    if (!a->writes) return;
    if (b->wrote > done && !(b->shown >> a->side & 1) && !is_beside(b, a->part)) missed(a, "writes", "wrote", b->writer);
    for (int s = 0; s < SIDES; s++) if (b->read[s] > done && !(b->ordered[s] & STAGES[a->side])) missed(a, "writes", "read", s);
}
static void take(const Act *a) {
    Buffer *b = buffer_of(a->buffer);
    if (a->reads) b->read[a->side] = serial, b->ordered[a->side] = 0;
    if (!a->writes) return;
    if (b->wrote <= done || b->shown >> a->side & 1 || b->writer != a->side || !is_beside(b, a->part)) b->count = 0;
    b->parts[b->count++] = a->part;
    b->wrote = serial, b->writer = a->side, b->seen = b->shown = b->reached = 0;
    memset(b->read, 0, sizeof b->read), memset(b->ordered, 0, sizeof b->ordered);
}
static void replay(VkCommandBuffer own) {
    List *l = list_of(own);
    for (uint32_t i = 0, to; i < l->count; i = to) {
        for (to = i + 1; to < l->count && l->all[to].step == l->all[i].step; to++) {}
        if (l->all[i].is_barrier) {
            for (uint32_t k = i; k < to; k++) wait_for(l->all[k].wait);
            continue;
        }
        for (uint32_t k = i; k < to; k++) check(&l->all[k]);
        for (uint32_t k = i; k < to; k++) if (!l->all[k].writes) take(&l->all[k]);
        for (uint32_t k = i; k < to; k++) if (l->all[k].writes) take(&l->all[k]);
    }
}
static void ended(VkFence own) {
    for (uint32_t i = 0; i < COUNT(sent); i++) if (sent[i].own == own && sent[i].serial > done) done = sent[i].serial;
}
static void tell(void) {
    const char *file = getenv("WAITS");
    FILE *f = file ? fopen(file, "w") : stderr;
    fprintf(f, "%llu runs, %llu copies, %llu waits, %llu missing\n", (unsigned long long)runs, (unsigned long long)copies, (unsigned long long)waits, (unsigned long long)missing);
    if (file) fclose(f);
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateShaderModule(VkDevice d, const VkShaderModuleCreateInfo *plan, const VkAllocationCallbacks *a, VkShaderModule *made) {
    VkResult r = next_vkCreateShaderModule(d, plan, a, made);
    if (!r) keep(&modules, (uint64_t)*made, uses_of(plan->pCode, plan->codeSize / 4));
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateComputePipelines(VkDevice d, VkPipelineCache cache, uint32_t count, const VkComputePipelineCreateInfo *plans, const VkAllocationCallbacks *a, VkPipeline *made) {
    VkResult r = next_vkCreateComputePipelines(d, cache, count, plans, a, made);
    for (uint32_t i = 0; i < count && !r; i++) {
        const VkShaderModuleCreateInfo *inside = plans[i].stage.pNext;
        while (inside && inside->sType != VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO) inside = inside->pNext;
        keep(&kernels, (uint64_t)made[i], plans[i].stage.module || !inside ? kept(&modules, (uint64_t)plans[i].stage.module) : uses_of(inside->pCode, inside->codeSize / 4));
    }
    return r;
}
static VKAPI_ATTR void VKAPI_CALL m_vkDestroyBuffer(VkDevice d, VkBuffer own, const VkAllocationCallbacks *a) {
    for (uint32_t i = 0; i < buffer_count; i++) if (buffers[i].own == (uint64_t)own) buffers[i] = buffers[--buffer_count];
    next_vkDestroyBuffer(d, own, a);
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkBeginCommandBuffer(VkCommandBuffer own, const VkCommandBufferBeginInfo *plan) {
    List *l = list_of(own);
    l->count = 0, l->kernel = 0;
    memset(l->held, 0, sizeof l->held);
    return next_vkBeginCommandBuffer(own, plan);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdBindPipeline(VkCommandBuffer own, VkPipelineBindPoint point, VkPipeline to) {
    if (point == VK_PIPELINE_BIND_POINT_COMPUTE) list_of(own)->kernel = (uint64_t)to;
    next_vkCmdBindPipeline(own, point, to);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdPushDescriptorSetKHR(VkCommandBuffer own, VkPipelineBindPoint point, VkPipelineLayout layout, uint32_t set, uint32_t count, const VkWriteDescriptorSet *all) {
    if (getenv("WAITS_BY_SETS")) abort();
    if (point == VK_PIPELINE_BIND_POINT_COMPUTE)
        for (uint32_t i = 0; i < count; i++) if (all[i].dstBinding < BUFFERS && all[i].pBufferInfo) list_of(own)->held[all[i].dstBinding] = (uint64_t)all[i].pBufferInfo->buffer;
    next_vkCmdPushDescriptorSetKHR(own, point, layout, set, count, all);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdDispatch(VkCommandBuffer own, uint32_t x, uint32_t y, uint32_t z) {
    List *l = list_of(own);
    Uses uses = kept(&kernels, l->kernel);
    runs++, step++;
    for (uint32_t i = 0; i < BUFFERS; i++) if ((uses.reads | uses.writes) >> i & 1) add(own, (Act){ .buffer = l->held[i], .part = { 0, VK_WHOLE_SIZE }, .side = KERNEL, .reads = uses.reads >> i & 1, .writes = uses.writes >> i & 1, .step = step });
    next_vkCmdDispatch(own, x, y, z);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdPipelineBarrier2(VkCommandBuffer own, const VkDependencyInfo *what) {
    waits++, step++;
    for (uint32_t i = 0; i < what->memoryBarrierCount; i++) add(own, (Act){ .is_barrier = 1, .wait = what->pMemoryBarriers[i], .step = step });
    next_vkCmdPipelineBarrier2(own, what);
}
static void copied(VkCommandBuffer own, VkBuffer from, VkBuffer to, uint32_t count, const VkBufferCopy *all) {
    copies++, step++;
    if (from) add(own, (Act){ .buffer = (uint64_t)from, .part = { 0, VK_WHOLE_SIZE }, .side = COPY, .reads = 1, .step = step });
    for (uint32_t i = 0; to && i < count; i++) add(own, (Act){ .buffer = (uint64_t)to, .part = { all[i].dstOffset, all[i].dstOffset + all[i].size }, .side = COPY, .writes = 1, .step = step });
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdCopyBuffer(VkCommandBuffer own, VkBuffer from, VkBuffer to, uint32_t count, const VkBufferCopy *all) {
    copied(own, from, to, count, all);
    next_vkCmdCopyBuffer(own, from, to, count, all);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdCopyBufferToImage(VkCommandBuffer own, VkBuffer from, VkImage to, VkImageLayout layout, uint32_t count, const VkBufferImageCopy *all) {
    copied(own, from, VK_NULL_HANDLE, 0, NULL);
    next_vkCmdCopyBufferToImage(own, from, to, layout, count, all);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdCopyImageToBuffer(VkCommandBuffer own, VkImage from, VkImageLayout layout, VkBuffer to, uint32_t count, const VkBufferImageCopy *all) {
    copied(own, VK_NULL_HANDLE, to, 1, &(VkBufferCopy){ .size = VK_WHOLE_SIZE });
    next_vkCmdCopyImageToBuffer(own, from, layout, to, count, all);
}
static VKAPI_ATTR void VKAPI_CALL m_vkCmdFillBuffer(VkCommandBuffer own, VkBuffer to, VkDeviceSize from, VkDeviceSize bytes, uint32_t by) {
    copied(own, VK_NULL_HANDLE, to, 1, &(VkBufferCopy){ .size = VK_WHOLE_SIZE });
    next_vkCmdFillBuffer(own, to, from, bytes, by);
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkQueueSubmit2(VkQueue queue, uint32_t count, const VkSubmitInfo2 *all, VkFence fence) {
    serial++;
    for (uint32_t i = 0; i < count; i++) for (uint32_t k = 0; k < all[i].commandBufferInfoCount; k++) replay(all[i].pCommandBufferInfos[k].commandBuffer);
    if (fence) sent[serial % COUNT(sent)] = (Sent){ fence, serial };
    return next_vkQueueSubmit2(queue, count, all, fence);
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkWaitForFences(VkDevice d, uint32_t count, const VkFence *all, VkBool32 every, uint64_t most) {
    VkResult r = next_vkWaitForFences(d, count, all, every, most);
    for (uint32_t i = 0; i < count && !r && (every || count == 1); i++) ended(all[i]);
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkGetFenceStatus(VkDevice d, VkFence own) {
    VkResult r = next_vkGetFenceStatus(d, own);
    if (!r) ended(own);
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkDeviceWaitIdle(VkDevice d) {
    VkResult r = next_vkDeviceWaitIdle(d);
    if (!r) done = serial;
    return r;
}
static VKAPI_ATTR void VKAPI_CALL m_vkDestroyDevice(VkDevice d, const VkAllocationCallbacks *a) {
    if (d == device) device = VK_NULL_HANDLE;
    next_vkDestroyDevice(d, a);
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateInstance(const VkInstanceCreateInfo *plan, const VkAllocationCallbacks *a, VkInstance *made) {
    VkLayerInstanceCreateInfo *link = (void *)plan->pNext;
    while (link && !(link->sType == VK_STRUCTURE_TYPE_LOADER_INSTANCE_CREATE_INFO && link->function == VK_LAYER_LINK_INFO)) link = (void *)link->pNext;
    if (!link) return VK_ERROR_INITIALIZATION_FAILED;
    PFN_vkGetInstanceProcAddr next = link->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    link->u.pLayerInfo = link->u.pLayerInfo->pNext;
    VkResult r = ((PFN_vkCreateInstance)next(NULL, "vkCreateInstance"))(plan, a, made);
    if (!r && !instance) of_instance = next, instance = *made, atexit(tell);
    return r;
}
static VKAPI_ATTR VkResult VKAPI_CALL m_vkCreateDevice(VkPhysicalDevice physical, const VkDeviceCreateInfo *plan, const VkAllocationCallbacks *a, VkDevice *made) {
    VkLayerDeviceCreateInfo *link = (void *)plan->pNext;
    while (link && !(link->sType == VK_STRUCTURE_TYPE_LOADER_DEVICE_CREATE_INFO && link->function == VK_LAYER_LINK_INFO)) link = (void *)link->pNext;
    if (!link) return VK_ERROR_INITIALIZATION_FAILED;
    PFN_vkGetInstanceProcAddr next = link->u.pLayerInfo->pfnNextGetInstanceProcAddr;
    PFN_vkGetDeviceProcAddr own = link->u.pLayerInfo->pfnNextGetDeviceProcAddr;
    link->u.pLayerInfo = link->u.pLayerInfo->pNext;
    VkResult r = ((PFN_vkCreateDevice)next(instance, "vkCreateDevice"))(physical, plan, a, made);
    if (r || device) return r;
    of_device = own, device = *made;
#define X(name) next_##name = (PFN_##name)own(*made, #name);
    LEAST(X)
#undef X
    return r;
}

static VKAPI_ATTR VkResult VKAPI_CALL m_vkEnumerateDeviceExtensionProperties(VkPhysicalDevice physical, const char *layer, uint32_t *count, VkExtensionProperties *out) {
    PFN_vkEnumerateDeviceExtensionProperties next = (void *)of_instance(instance, "vkEnumerateDeviceExtensionProperties");
    if (layer || !getenv("WAITS_BY_SETS")) return next(physical, layer, count, out);
    uint32_t all = 0, kept = 0, room = *count;
    VkResult r = next(physical, NULL, &all, NULL);
    VkExtensionProperties *has = calloc(all + 1, sizeof *has);
    if (!r) r = next(physical, NULL, &all, has);
    for (uint32_t i = 0; i < all; i++) {
        if (!strcmp(has[i].extensionName, "VK_KHR_push_descriptor")) continue;
        if (out && kept < room) out[kept] = has[i];
        kept++;
    }
    free(has);
    *count = out && room < kept ? room : kept;
    return r ? r : out && room < kept ? VK_INCOMPLETE : VK_SUCCESS;
}

static PFN_vkVoidFunction ours(const char *name) {
#define X(n) if (!strcmp(name, #n)) return (PFN_vkVoidFunction)m_##n;
    LEAST(X)
#undef X
    return NULL;
}
OUT VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL waits_of_device(VkDevice d, const char *name) {
    if (!strcmp(name, "vkGetDeviceProcAddr")) return (PFN_vkVoidFunction)waits_of_device;
    PFN_vkVoidFunction next = of_device(d, name), own = next && d == device ? ours(name) : NULL;
    return own ? own : next;
}
OUT VKAPI_ATTR PFN_vkVoidFunction VKAPI_CALL waits_of_instance(VkInstance i, const char *name) {
    if (!strcmp(name, "vkGetInstanceProcAddr")) return (PFN_vkVoidFunction)waits_of_instance;
    if (!strcmp(name, "vkGetDeviceProcAddr")) return (PFN_vkVoidFunction)waits_of_device;
    if (!strcmp(name, "vkCreateInstance")) return (PFN_vkVoidFunction)m_vkCreateInstance;
    if (!strcmp(name, "vkCreateDevice")) return (PFN_vkVoidFunction)m_vkCreateDevice;
    if (!strcmp(name, "vkEnumerateDeviceExtensionProperties")) return (PFN_vkVoidFunction)m_vkEnumerateDeviceExtensionProperties;
    if (!of_instance) return NULL;
    PFN_vkVoidFunction next = of_instance(i, name), own = next ? ours(name) : NULL;
    return own ? own : next;
}
OUT VKAPI_ATTR VkResult VKAPI_CALL vkNegotiateLoaderLayerInterfaceVersion(VkNegotiateLayerInterface *v) {
    v->loaderLayerInterfaceVersion = 2;
    v->pfnGetInstanceProcAddr = waits_of_instance, v->pfnGetDeviceProcAddr = waits_of_device, v->pfnGetPhysicalDeviceProcAddr = NULL;
    return VK_SUCCESS;
}
