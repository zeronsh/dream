#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#undef near
#undef NEAR
#undef far
#undef FAR
#endif
#include <vulkan/vulkan.h>

#define SLOTS 3
#define DO(x) do { VkResult r_ = (x); if (r_ < 0) { fprintf(stderr, "%s:%d: error %d of Vulkan\n", __FILE__, __LINE__, r_); exit(1); } } while (0)
#define COUNT(a) (sizeof(a) / sizeof(*(a)))

typedef struct { VkBuffer own; VkDeviceMemory memory; void *at; VkDeviceSize bytes; } Room;
typedef struct { VkImage own; VkImageView view; VkDeviceMemory memory; VkFormat format; uint32_t width, height; } Picture;
typedef struct { const uint32_t *code; size_t bytes; } Code;
typedef struct { VkCommandPool pool; VkCommandBuffer list; VkFence fence; Room ring; int is_sent; } Slot;

static struct {
    VkInstance instance;
    VkPhysicalDevice physical;
    VkDevice device;
    VkQueue queue;
    uint32_t family;
    int is_near_and_seen, whole_subgroups;
    VkPhysicalDeviceMemoryProperties memory;
    VkPhysicalDeviceProperties about;
    PFN_vkCmdPushDescriptorSetKHR push;
    Slot slots[SLOTS];
    int at;
} card;

static double micros(void) {
#ifdef _WIN32
    LARGE_INTEGER n, f;
    QueryPerformanceCounter(&n);
    QueryPerformanceFrequency(&f);
    return (double)n.QuadPart * 1e6 / (double)f.QuadPart;
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e6 + (double)t.tv_nsec / 1e3;
#endif
}

static int memory_kind(uint32_t allowed, VkMemoryPropertyFlags wish) {
    for (uint32_t i = 0; i < card.memory.memoryTypeCount; i++)
        if (allowed >> i & 1 && (card.memory.memoryTypes[i].propertyFlags & wish) == wish) return (int)i;
    return -1;
}

static VkDeviceMemory memory_for(VkMemoryRequirements needs, const VkMemoryPropertyFlags *wishes, int count, VkImage image) {
    int kind = -1;
    for (int i = 0; i < count && kind < 0; i++) kind = memory_kind(needs.memoryTypeBits, wishes[i]);
    VkMemoryDedicatedAllocateInfo own = { VK_STRUCTURE_TYPE_MEMORY_DEDICATED_ALLOCATE_INFO, .image = image };
    VkMemoryAllocateInfo plan = { VK_STRUCTURE_TYPE_MEMORY_ALLOCATE_INFO, image ? &own : NULL, needs.size, (uint32_t)kind };
    VkDeviceMemory memory;
    DO(vkAllocateMemory(card.device, &plan, NULL, &memory));
    return memory;
}

enum { NEAR = VK_MEMORY_PROPERTY_DEVICE_LOCAL_BIT, SEEN = VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT | VK_MEMORY_PROPERTY_HOST_COHERENT_BIT, CACHED = VK_MEMORY_PROPERTY_HOST_CACHED_BIT };

static Room room(VkDeviceSize bytes, VkBufferUsageFlags usage, VkMemoryPropertyFlags first, VkMemoryPropertyFlags second) {
    Room r = { .bytes = bytes };
    VkBufferCreateInfo plan = { VK_STRUCTURE_TYPE_BUFFER_CREATE_INFO, .size = bytes, .usage = usage };
    DO(vkCreateBuffer(card.device, &plan, NULL, &r.own));
    VkMemoryRequirements needs;
    vkGetBufferMemoryRequirements(card.device, r.own, &needs);
    VkMemoryPropertyFlags wishes[3] = { first, second, 0 };
    r.memory = memory_for(needs, wishes, 3, NULL);
    DO(vkBindBufferMemory(card.device, r.own, r.memory, 0));
    if ((first | second) & VK_MEMORY_PROPERTY_HOST_VISIBLE_BIT) DO(vkMapMemory(card.device, r.memory, 0, bytes, 0, &r.at));
    return r;
}

static void open_card(void) {
    VkApplicationInfo about = { VK_STRUCTURE_TYPE_APPLICATION_INFO, .apiVersion = VK_API_VERSION_1_3 };
    VkInstanceCreateInfo plan = { VK_STRUCTURE_TYPE_INSTANCE_CREATE_INFO, .pApplicationInfo = &about };
    DO(vkCreateInstance(&plan, NULL, &card.instance));
    VkPhysicalDevice all[8];
    uint32_t count = 8, best = 0;
    DO(vkEnumeratePhysicalDevices(card.instance, &count, all));
    for (uint32_t i = 0; i < count; i++) {
        VkPhysicalDeviceProperties p;
        vkGetPhysicalDeviceProperties(all[i], &p);
        uint32_t rank = p.apiVersion < VK_API_VERSION_1_3 ? 0 : p.deviceType == VK_PHYSICAL_DEVICE_TYPE_CPU ? 1 : 2;
        if (rank > best) best = rank, card.physical = all[i], card.about = p;
    }
    if (!best) { puts("skipped: this machine has no GPU"); exit(0); }
    VkQueueFamilyProperties families[16];
    count = 16;
    vkGetPhysicalDeviceQueueFamilyProperties(card.physical, &count, families);
    for (uint32_t i = count; i-- > 0;)
        if ((families[i].queueFlags & 3) == 3) card.family = i;
    vkGetPhysicalDeviceMemoryProperties(card.physical, &card.memory);
    VkDeviceSize near = 0, both = 0;
    for (uint32_t i = 0; i < card.memory.memoryTypeCount; i++) {
        VkMemoryType t = card.memory.memoryTypes[i];
        VkDeviceSize bytes = card.memory.memoryHeaps[t.heapIndex].size;
        if (t.propertyFlags & NEAR && bytes > near) near = bytes;
        if ((t.propertyFlags & (NEAR | SEEN)) == (NEAR | SEEN) && bytes > both) both = bytes;
    }
    card.is_near_and_seen = near == both && !getenv("FAR");
    float weight = 1;
    VkDeviceQueueCreateInfo queue = { VK_STRUCTURE_TYPE_DEVICE_QUEUE_CREATE_INFO, .queueFamilyIndex = card.family, .queueCount = 1, .pQueuePriorities = &weight };
    VkPhysicalDeviceVulkan13Features modern = { VK_STRUCTURE_TYPE_PHYSICAL_DEVICE_VULKAN_1_3_FEATURES, .dynamicRendering = 1, .synchronization2 = 1, .computeFullSubgroups = 1 };
    VkPhysicalDeviceFeatures used = { .multiDrawIndirect = 1, .drawIndirectFirstInstance = 1 };
    const char *names[] = { VK_KHR_PUSH_DESCRIPTOR_EXTENSION_NAME };
    VkDeviceCreateInfo device = { VK_STRUCTURE_TYPE_DEVICE_CREATE_INFO, &modern, .queueCreateInfoCount = 1, .pQueueCreateInfos = &queue, .enabledExtensionCount = 1, .ppEnabledExtensionNames = names, .pEnabledFeatures = &used };
    DO(vkCreateDevice(card.physical, &device, NULL, &card.device));
    vkGetDeviceQueue(card.device, card.family, 0, &card.queue);
    card.push = (PFN_vkCmdPushDescriptorSetKHR)vkGetDeviceProcAddr(card.device, "vkCmdPushDescriptorSetKHR");
    for (int i = 0; i < SLOTS; i++) {
        Slot *s = &card.slots[i];
        VkCommandPoolCreateInfo pool = { VK_STRUCTURE_TYPE_COMMAND_POOL_CREATE_INFO, .queueFamilyIndex = card.family };
        DO(vkCreateCommandPool(card.device, &pool, NULL, &s->pool));
        VkCommandBufferAllocateInfo list = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_ALLOCATE_INFO, .commandPool = s->pool, .commandBufferCount = 1 };
        DO(vkAllocateCommandBuffers(card.device, &list, &s->list));
        VkFenceCreateInfo fence = { VK_STRUCTURE_TYPE_FENCE_CREATE_INFO };
        DO(vkCreateFence(card.device, &fence, NULL, &s->fence));
    }
}

static void finish(Slot *s) {
    if (!s->is_sent) return;
    DO(vkWaitForFences(card.device, 1, &s->fence, 1, UINT64_MAX));
    DO(vkResetFences(card.device, 1, &s->fence));
    s->is_sent = 0;
}

static void finish_all(void) {
    for (int i = 0; i < SLOTS; i++) finish(&card.slots[i]);
}

static void close_card(void) {
    DO(vkDeviceWaitIdle(card.device));
    vkDestroyDevice(card.device, NULL);
    vkDestroyInstance(card.instance, NULL);
}

static Slot *begin(void) {
    card.at = (card.at + 1) % SLOTS;
    Slot *s = &card.slots[card.at];
    finish(s);
    DO(vkResetCommandPool(card.device, s->pool, 0));
    VkCommandBufferBeginInfo plan = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_BEGIN_INFO, .flags = VK_COMMAND_BUFFER_USAGE_ONE_TIME_SUBMIT_BIT };
    DO(vkBeginCommandBuffer(s->list, &plan));
    return s;
}

static void send(Slot *s) {
    DO(vkEndCommandBuffer(s->list));
    VkCommandBufferSubmitInfo list = { VK_STRUCTURE_TYPE_COMMAND_BUFFER_SUBMIT_INFO, .commandBuffer = s->list };
    VkSubmitInfo2 plan = { VK_STRUCTURE_TYPE_SUBMIT_INFO_2, .commandBufferInfoCount = 1, .pCommandBufferInfos = &list };
    DO(vkQueueSubmit2(card.queue, 1, &plan, s->fence));
    s->is_sent = 1;
}

__attribute__((unused)) static void reserve(Slot *s, size_t bytes) {
    if (s->ring.bytes >= bytes) return;
    if (s->ring.own) vkDestroyBuffer(card.device, s->ring.own, NULL), vkFreeMemory(card.device, s->ring.memory, NULL);
    s->ring = room(bytes + bytes / 2, VK_BUFFER_USAGE_STORAGE_BUFFER_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT, NEAR | SEEN, SEEN);
}

static void barrier(VkCommandBuffer list, VkPipelineStageFlags2 from, VkAccessFlags2 wrote, VkPipelineStageFlags2 to, VkAccessFlags2 reads) {
    VkMemoryBarrier2 one = { VK_STRUCTURE_TYPE_MEMORY_BARRIER_2, NULL, from, wrote, to, reads };
    VkDependencyInfo all = { VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .memoryBarrierCount = 1, .pMemoryBarriers = &one };
    vkCmdPipelineBarrier2(list, &all);
}

__attribute__((unused)) static void turn(VkCommandBuffer list, VkImage image, VkImageAspectFlags aspect, VkImageLayout to) {
    VkImageMemoryBarrier2 one = { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_WRITE_BIT, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_READ_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT, VK_IMAGE_LAYOUT_UNDEFINED, to, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, image, { aspect, 0, 1, 0, 1 } };
    VkDependencyInfo all = { VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &one };
    vkCmdPipelineBarrier2(list, &all);
}

static struct { Slot *slot; Room rooms[16]; int count; } opening;

__attribute__((unused)) static Room empty(VkDeviceSize bytes, VkBufferUsageFlags usage) { return room(bytes, usage, NEAR, NEAR); }

__attribute__((unused)) static Room filled(const void *from, VkDeviceSize bytes, VkBufferUsageFlags usage) {
    usage |= VK_BUFFER_USAGE_TRANSFER_DST_BIT | VK_BUFFER_USAGE_TRANSFER_SRC_BIT;
    if (card.is_near_and_seen) {
        Room r = room(bytes, usage, NEAR | SEEN, SEEN);
        memcpy(r.at, from, bytes);
        return r;
    }
    Room r = room(bytes, usage, NEAR, NEAR);
    if (!opening.slot) opening.slot = begin();
    VkCommandBuffer list = opening.slot->list;
    Room far = room(bytes, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, SEEN, SEEN);
    memcpy(far.at, from, bytes);
    vkCmdCopyBuffer(list, far.own, r.own, 1, &(VkBufferCopy){ .size = bytes });
    opening.rooms[opening.count++] = far;
    return r;
}

static void launch(void) {
    if (!opening.slot) return;
    barrier(opening.slot->list, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_READ_BIT | VK_ACCESS_2_MEMORY_WRITE_BIT);
    send(opening.slot);
}

static void landed(void) {
    finish_all();
    while (opening.count > 0) {
        Room far = opening.rooms[--opening.count];
        vkDestroyBuffer(card.device, far.own, NULL);
        vkFreeMemory(card.device, far.memory, NULL);
    }
}

static Picture picture(uint32_t width, uint32_t height, VkFormat format, VkImageUsageFlags usage) {
    Picture p = { .format = format, .width = width, .height = height };
    VkImageCreateInfo plan = { VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .imageType = VK_IMAGE_TYPE_2D, .format = format, .extent = { width, height, 1 }, .mipLevels = 1, .arrayLayers = 1, .samples = 1, .usage = usage };
    DO(vkCreateImage(card.device, &plan, NULL, &p.own));
    VkMemoryRequirements needs;
    vkGetImageMemoryRequirements(card.device, p.own, &needs);
    VkMemoryPropertyFlags wishes[2] = { NEAR, 0 };
    p.memory = memory_for(needs, wishes, 2, p.own);
    DO(vkBindImageMemory(card.device, p.own, p.memory, 0));
    VkImageAspectFlags aspect = format == VK_FORMAT_D32_SFLOAT ? VK_IMAGE_ASPECT_DEPTH_BIT : VK_IMAGE_ASPECT_COLOR_BIT;
    VkImageViewCreateInfo view = { VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .image = p.own, .viewType = VK_IMAGE_VIEW_TYPE_2D, .format = format, .subresourceRange = { aspect, 0, 1, 0, 1 } };
    DO(vkCreateImageView(card.device, &view, NULL, &p.view));
    return p;
}

static VkShaderModule module_of(Code code) {
    VkShaderModuleCreateInfo plan = { VK_STRUCTURE_TYPE_SHADER_MODULE_CREATE_INFO, .codeSize = code.bytes, .pCode = code.code };
    VkShaderModule made;
    DO(vkCreateShaderModule(card.device, &plan, NULL, &made));
    return made;
}

typedef struct { uint32_t place; VkDescriptorType kind; VkShaderStageFlags stages; VkSampler sampler; } Place;

static VkDescriptorSetLayout places(const Place *all, uint32_t count) {
    VkDescriptorSetLayoutBinding b[16] = { 0 };
    for (uint32_t i = 0; i < count; i++) b[i] = (VkDescriptorSetLayoutBinding){ all[i].place, all[i].kind, 1, all[i].stages, all[i].sampler ? &all[i].sampler : NULL };
    VkDescriptorSetLayoutCreateInfo plan = { VK_STRUCTURE_TYPE_DESCRIPTOR_SET_LAYOUT_CREATE_INFO, NULL, VK_DESCRIPTOR_SET_LAYOUT_CREATE_PUSH_DESCRIPTOR_BIT_KHR, count, b };
    VkDescriptorSetLayout made;
    DO(vkCreateDescriptorSetLayout(card.device, &plan, NULL, &made));
    return made;
}

static VkPipelineLayout layout(const Place *all, uint32_t count, VkShaderStageFlags stages, uint32_t pushed) {
    VkDescriptorSetLayout set = places(all, count);
    VkPushConstantRange range = { stages, 0, pushed };
    VkPipelineLayoutCreateInfo plan = { VK_STRUCTURE_TYPE_PIPELINE_LAYOUT_CREATE_INFO, .setLayoutCount = 1, .pSetLayouts = &set, .pushConstantRangeCount = pushed > 0, .pPushConstantRanges = &range };
    VkPipelineLayout made;
    DO(vkCreatePipelineLayout(card.device, &plan, NULL, &made));
    return made;
}

__attribute__((unused)) static VkPipeline kernel(VkPipelineLayout layout, Code code) {
    VkShaderModule own = module_of(code);
    VkComputePipelineCreateInfo plan = { VK_STRUCTURE_TYPE_COMPUTE_PIPELINE_CREATE_INFO, .stage = { VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .flags = card.whole_subgroups ? VK_PIPELINE_SHADER_STAGE_CREATE_REQUIRE_FULL_SUBGROUPS_BIT : 0, .stage = VK_SHADER_STAGE_COMPUTE_BIT, .module = own, .pName = "main" }, .layout = layout };
    VkPipeline made;
    DO(vkCreateComputePipelines(card.device, NULL, 1, &plan, NULL, &made));
    vkDestroyShaderModule(card.device, own, NULL);
    return made;
}

typedef struct { VkPipelineLayout layout; Code points, colors; VkFormat color, depth; VkPrimitiveTopology shape; int culls, writes_depth, tests_depth, blends; } Drawing;

__attribute__((unused)) static VkPipeline drawing(Drawing d) {
    VkShaderModule points = module_of(d.points), colors = d.colors.code ? module_of(d.colors) : NULL;
    VkPipelineShaderStageCreateInfo stages[2] = {
        { VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_VERTEX_BIT, .module = points, .pName = "main" },
        { VK_STRUCTURE_TYPE_PIPELINE_SHADER_STAGE_CREATE_INFO, .stage = VK_SHADER_STAGE_FRAGMENT_BIT, .module = colors, .pName = "main" },
    };
    VkPipelineVertexInputStateCreateInfo input = { VK_STRUCTURE_TYPE_PIPELINE_VERTEX_INPUT_STATE_CREATE_INFO };
    VkPipelineInputAssemblyStateCreateInfo shape = { VK_STRUCTURE_TYPE_PIPELINE_INPUT_ASSEMBLY_STATE_CREATE_INFO, .topology = d.shape };
    VkPipelineViewportStateCreateInfo area = { VK_STRUCTURE_TYPE_PIPELINE_VIEWPORT_STATE_CREATE_INFO, .viewportCount = 1, .scissorCount = 1 };
    VkPipelineRasterizationStateCreateInfo faces = { VK_STRUCTURE_TYPE_PIPELINE_RASTERIZATION_STATE_CREATE_INFO, .cullMode = d.culls ? VK_CULL_MODE_BACK_BIT : 0, .frontFace = VK_FRONT_FACE_COUNTER_CLOCKWISE, .lineWidth = 1 };
    VkPipelineMultisampleStateCreateInfo samples = { VK_STRUCTURE_TYPE_PIPELINE_MULTISAMPLE_STATE_CREATE_INFO, .rasterizationSamples = 1 };
    VkPipelineDepthStencilStateCreateInfo deep = { VK_STRUCTURE_TYPE_PIPELINE_DEPTH_STENCIL_STATE_CREATE_INFO, .depthTestEnable = d.tests_depth, .depthWriteEnable = d.writes_depth, .depthCompareOp = VK_COMPARE_OP_LESS };
    VkBlendFactor from = d.blends == 3 ? VK_BLEND_FACTOR_SRC_ALPHA : VK_BLEND_FACTOR_ONE, to = d.blends == 2 ? VK_BLEND_FACTOR_ONE : VK_BLEND_FACTOR_ONE_MINUS_SRC_ALPHA;
    VkPipelineColorBlendAttachmentState blend = { d.blends != 0, from, to, VK_BLEND_OP_ADD, VK_BLEND_FACTOR_ONE, to, VK_BLEND_OP_ADD, 15 };
    VkPipelineColorBlendStateCreateInfo blends = { VK_STRUCTURE_TYPE_PIPELINE_COLOR_BLEND_STATE_CREATE_INFO, .attachmentCount = d.color != 0, .pAttachments = &blend };
    VkDynamicState moves[2] = { VK_DYNAMIC_STATE_VIEWPORT, VK_DYNAMIC_STATE_SCISSOR };
    VkPipelineDynamicStateCreateInfo dynamic = { VK_STRUCTURE_TYPE_PIPELINE_DYNAMIC_STATE_CREATE_INFO, .dynamicStateCount = 2, .pDynamicStates = moves };
    VkPipelineRenderingCreateInfo target = { VK_STRUCTURE_TYPE_PIPELINE_RENDERING_CREATE_INFO, .colorAttachmentCount = d.color != 0, .pColorAttachmentFormats = &d.color, .depthAttachmentFormat = d.depth };
    VkGraphicsPipelineCreateInfo plan = { VK_STRUCTURE_TYPE_GRAPHICS_PIPELINE_CREATE_INFO, &target, 0, colors ? 2 : 1, stages, &input, &shape, NULL, &area, &faces, &samples, &deep, &blends, &dynamic, d.layout };
    VkPipeline made;
    DO(vkCreateGraphicsPipelines(card.device, NULL, 1, &plan, NULL, &made));
    vkDestroyShaderModule(card.device, points, NULL);
    if (colors) vkDestroyShaderModule(card.device, colors, NULL);
    return made;
}

__attribute__((unused)) static void draw_into(VkCommandBuffer list, const Picture *color, const float *clear, const Picture *depth, VkImageLayout depth_layout, int keeps_depth) {
    uint32_t width = color ? color->width : depth->width, height = color ? color->height : depth->height;
    VkRenderingAttachmentInfo target = { VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO, .imageView = color ? color->view : NULL, .imageLayout = VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, .loadOp = clear ? VK_ATTACHMENT_LOAD_OP_CLEAR : VK_ATTACHMENT_LOAD_OP_LOAD, .storeOp = VK_ATTACHMENT_STORE_OP_STORE };
    if (clear) memcpy(target.clearValue.color.float32, clear, 16);
    VkRenderingAttachmentInfo deep = { VK_STRUCTURE_TYPE_RENDERING_ATTACHMENT_INFO, .imageView = depth ? depth->view : NULL, .imageLayout = depth_layout, .loadOp = VK_ATTACHMENT_LOAD_OP_CLEAR, .storeOp = keeps_depth ? VK_ATTACHMENT_STORE_OP_STORE : VK_ATTACHMENT_STORE_OP_DONT_CARE, .clearValue.depthStencil.depth = 1 };
    VkRect2D area = { { 0, 0 }, { width, height } };
    VkRenderingInfo plan = { VK_STRUCTURE_TYPE_RENDERING_INFO, .renderArea = area, .layerCount = 1, .colorAttachmentCount = color != NULL, .pColorAttachments = &target, .pDepthAttachment = depth ? &deep : NULL };
    vkCmdBeginRendering(list, &plan);
    VkViewport view = { 0, (float)height, (float)width, -(float)height, 0, 1 };
    vkCmdSetViewport(list, 0, 1, &view);
    vkCmdSetScissor(list, 0, 1, &area);
}

typedef struct { VkWriteDescriptorSet all[16]; VkDescriptorBufferInfo rooms[16]; VkDescriptorImageInfo images[16]; uint32_t count; } Given;

__attribute__((unused)) static void give(Given *g, uint32_t place, VkBuffer buffer, VkDeviceSize at, VkDeviceSize bytes) {
    g->rooms[g->count] = (VkDescriptorBufferInfo){ buffer, at, bytes };
    g->all[g->count] = (VkWriteDescriptorSet){ VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstBinding = place, .descriptorCount = 1, .descriptorType = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER, .pBufferInfo = &g->rooms[g->count] };
    g->count++;
}

__attribute__((unused)) static void show(Given *g, uint32_t place, VkDescriptorType kind, VkImageView view, VkImageLayout layout) {
    g->images[g->count] = (VkDescriptorImageInfo){ .imageView = view, .imageLayout = layout };
    g->all[g->count] = (VkWriteDescriptorSet){ VK_STRUCTURE_TYPE_WRITE_DESCRIPTOR_SET, .dstBinding = place, .descriptorCount = 1, .descriptorType = kind, .pImageInfo = &g->images[g->count] };
    g->count++;
}

static void push_given(VkCommandBuffer list, VkPipelineBindPoint point, VkPipelineLayout layout, const Given *g) {
    card.push(list, point, layout, 0, g->count, g->all);
}

static void save(Picture p, VkImageLayout now, const char *file) {
    size_t each = p.format == VK_FORMAT_R16G16B16A16_SFLOAT ? 8 : 4, bytes = each * p.width * p.height;
    Room out = room(bytes, VK_BUFFER_USAGE_TRANSFER_DST_BIT, SEEN | CACHED, SEEN);
    Slot *s = begin();
    barrier(s->list, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_WRITE_BIT, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_READ_BIT);
    VkBufferImageCopy part = { .imageSubresource = { VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1 }, .imageExtent = { p.width, p.height, 1 } };
    VkImageMemoryBarrier2 one = { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_WRITE_BIT, VK_PIPELINE_STAGE_2_ALL_COMMANDS_BIT, VK_ACCESS_2_MEMORY_READ_BIT, now, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, p.own, { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } };
    vkCmdPipelineBarrier2(s->list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &one });
    vkCmdCopyImageToBuffer(s->list, p.own, VK_IMAGE_LAYOUT_TRANSFER_SRC_OPTIMAL, out.own, 1, &part);
    barrier(s->list, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_HOST_BIT, VK_ACCESS_2_HOST_READ_BIT);
    send(s);
    finish(s);
    FILE *f = fopen(file, "wb");
    fwrite(out.at, 1, bytes, f);
    fclose(f);
}

static int number(int count, char **all, int at, int other) { return at < count ? atoi(all[at]) : other; }
