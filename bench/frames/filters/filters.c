#include "../hand/card.h"
#include "filters.spv.h"

enum { LEVELS = 5, SPAN = 30, PHOTO = 1024, FULL = 0, DOWN = 1, UP = DOWN + LEVELS, SHOWN = UP + LEVELS - 1, ALL };

typedef struct { VkDeviceMemory memory; VkDeviceSize bytes; Picture all[ALL]; int is_old; } Set;

static uint32_t most(uint32_t a, uint32_t b) { return a > b ? a : b; }

static void drop(Set *s) {
    for (int i = 0; i < ALL; i++) if (s->all[i].own) vkDestroyImageView(card.device, s->all[i].view, NULL), vkDestroyImage(card.device, s->all[i].own, NULL), s->all[i].own = NULL;
}

static void make(Set *s, uint32_t width, uint32_t height) {
    drop(s);
    VkDeviceSize at[ALL], bytes = 0;
    uint32_t allowed = ~0u;
    for (int i = 0; i < ALL; i++) {
        int level = i == FULL || i == SHOWN ? 0 : i < UP ? i - DOWN + 1 : i - UP + 1;
        Picture *p = &s->all[i];
        *p = (Picture){ .format = i == SHOWN ? VK_FORMAT_R8G8B8A8_UNORM : VK_FORMAT_R16G16B16A16_SFLOAT, .width = most(width >> level, 1), .height = most(height >> level, 1) };
        VkImageCreateInfo plan = { VK_STRUCTURE_TYPE_IMAGE_CREATE_INFO, .imageType = VK_IMAGE_TYPE_2D, .format = p->format, .extent = { p->width, p->height, 1 }, .mipLevels = 1, .arrayLayers = 1, .samples = 1, .usage = VK_IMAGE_USAGE_STORAGE_BIT | (i == SHOWN ? VK_IMAGE_USAGE_TRANSFER_SRC_BIT : VK_IMAGE_USAGE_SAMPLED_BIT) };
        DO(vkCreateImage(card.device, &plan, NULL, &p->own));
        VkMemoryRequirements needs;
        vkGetImageMemoryRequirements(card.device, p->own, &needs);
        at[i] = (bytes + needs.alignment - 1) / needs.alignment * needs.alignment;
        bytes = at[i] + needs.size, allowed &= needs.memoryTypeBits;
    }
    if (bytes > s->bytes) {
        if (s->memory) vkFreeMemory(card.device, s->memory, NULL);
        VkMemoryPropertyFlags wishes[2] = { NEAR, 0 };
        s->memory = memory_for((VkMemoryRequirements){ bytes, 1, allowed }, wishes, 2, NULL), s->bytes = bytes;
    }
    for (int i = 0; i < ALL; i++) {
        Picture *p = &s->all[i];
        DO(vkBindImageMemory(card.device, p->own, s->memory, at[i]));
        VkImageViewCreateInfo view = { VK_STRUCTURE_TYPE_IMAGE_VIEW_CREATE_INFO, .image = p->own, .viewType = VK_IMAGE_VIEW_TYPE_2D, .format = p->format, .subresourceRange = { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } };
        DO(vkCreateImageView(card.device, &view, NULL, &p->view));
    }
}

static VkImageMemoryBarrier2 turned(Picture p, int is_read) {
    return (VkImageMemoryBarrier2){ VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, is_read ? VK_ACCESS_2_SHADER_SAMPLED_READ_BIT : VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, is_read ? VK_IMAGE_LAYOUT_GENERAL : VK_IMAGE_LAYOUT_UNDEFINED, is_read ? VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL : VK_IMAGE_LAYOUT_GENERAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, p.own, { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } };
}

static void turns(VkCommandBuffer list, const VkImageMemoryBarrier2 *all, uint32_t count) {
    vkCmdPipelineBarrier2(list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = count, .pImageMemoryBarriers = all });
}

static void run(VkCommandBuffer list, VkPipelineLayout layout, const Picture *from, const Picture *with, const Picture *to) {
    Given g;
    g.count = 0;
    show(&g, 0, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, from->view, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
    if (with) show(&g, 1, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, with->view, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
    show(&g, 2, VK_DESCRIPTOR_TYPE_STORAGE_IMAGE, to->view, VK_IMAGE_LAYOUT_GENERAL);
    push_given(list, VK_PIPELINE_BIND_POINT_COMPUTE, layout, &g);
    vkCmdDispatch(list, (to->width + 7) / 8, (to->height + 7) / 8, 1);
}

static uint32_t seed = 88172645;
static float next(void) {
    seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5;
    return (float)(seed >> 8) / 16777216.0f;
}

static Picture photo(void) {
    Picture p = picture(PHOTO, PHOTO, VK_FORMAT_B8G8R8A8_UNORM, VK_IMAGE_USAGE_SAMPLED_BIT | VK_IMAGE_USAGE_TRANSFER_DST_BIT);
    Room far = room(PHOTO * PHOTO * 4, VK_BUFFER_USAGE_TRANSFER_SRC_BIT, SEEN, SEEN);
    uint8_t *to = far.at;
    for (uint32_t y = 0; y < PHOTO; y++)
        for (uint32_t x = 0; x < PHOTO; x++, to += 4) {
            float grain = next() * 40, base = (x / 64 + y / 64) % 5 == 0 ? 200 : 40, u = (float)x / PHOTO, v = (float)y / PHOTO;
            to[0] = (uint8_t)(base * (1 - u) + grain), to[1] = (uint8_t)(base * v + grain), to[2] = (uint8_t)(base * u + grain), to[3] = 255;
        }
    if (!opening.slot) opening.slot = begin();
    VkCommandBuffer list = opening.slot->list;
    turn(list, p.own, VK_IMAGE_ASPECT_COLOR_BIT, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL);
    VkBufferImageCopy whole = { .imageSubresource = { VK_IMAGE_ASPECT_COLOR_BIT, 0, 0, 1 }, .imageExtent = { PHOTO, PHOTO, 1 } };
    vkCmdCopyBufferToImage(list, far.own, p.own, VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL, 1, &whole);
    VkImageMemoryBarrier2 done = turned(p, 1);
    done.srcStageMask = VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, done.srcAccessMask = VK_ACCESS_2_TRANSFER_WRITE_BIT, done.oldLayout = VK_IMAGE_LAYOUT_TRANSFER_DST_OPTIMAL;
    turns(list, &done, 1);
    opening.rooms[opening.count++] = far;
    return p;
}

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t width = number(argc, argv, 1, 1920), height = number(argc, argv, 2, 1080), frames = number(argc, argv, 3, 600);
    open_card();
    Picture source = photo();
    launch();

    VkSamplerCreateInfo plan = { VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO, .magFilter = VK_FILTER_LINEAR, .minFilter = VK_FILTER_LINEAR, .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE };
    VkSampler sampler;
    DO(vkCreateSampler(card.device, &plan, NULL, &sampler));
    const VkShaderStageFlags AT_KERNEL = VK_SHADER_STAGE_COMPUTE_BIT;
    const VkDescriptorType SAMPLED = VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER;
    VkPipelineLayout moves = layout((Place[]){ { 0, SAMPLED, AT_KERNEL, sampler }, { 1, SAMPLED, AT_KERNEL, sampler }, { 2, VK_DESCRIPTOR_TYPE_STORAGE_IMAGE, AT_KERNEL } }, 3, AT_KERNEL, 12);
    VkPipeline lifted = kernel(moves, CODE(lifted_comp)), halved = kernel(moves, CODE(halved_comp)), joined = kernel(moves, CODE(joined_comp)), finished = kernel(moves, CODE(finished_comp));

    Set sets[2] = { 0 }, *now = &sets[0];
    make(now, width, height);
    for (uint32_t frame = 0; frame < frames; frame++) {
        Slot *s = begin();
        if (frame > 0 && frame % SPAN == 0) {
            uint32_t parts = (uint32_t[]){ 4, 3, 2, 3 }[frame / SPAN % 4];
            now = now == sets ? sets + 1 : sets;
            make(now, width * parts / 4, height * parts / 4);
        }
        VkCommandBuffer list = s->list;
        Picture *all = now->all;
        float t = (float)(frame % 240) / 240.0f, given[3] = { t * 0.25f, 0.25f - t * 0.25f, 0.75f };
        VkImageMemoryBarrier2 fresh[ALL];
        for (int i = 0; i < ALL; i++) fresh[i] = turned(all[i], 0);
        turns(list, fresh, ALL);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, lifted);
        vkCmdPushConstants(list, moves, AT_KERNEL, 0, 12, given);
        run(list, moves, &source, NULL, &all[FULL]);
        VkImageMemoryBarrier2 done = turned(all[FULL], 1);
        turns(list, &done, 1);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, halved);
        for (int i = 0; i < LEVELS; i++) {
            run(list, moves, &all[i ? DOWN + i - 1 : FULL], NULL, &all[DOWN + i]);
            done = turned(all[DOWN + i], 1);
            turns(list, &done, 1);
        }
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, joined);
        for (int i = LEVELS - 2; i >= 0; i--) {
            run(list, moves, &all[i == LEVELS - 2 ? DOWN + i + 1 : UP + i + 1], &all[DOWN + i], &all[UP + i]);
            done = turned(all[UP + i], 1);
            turns(list, &done, 1);
        }
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, finished);
        run(list, moves, &all[FULL], &all[UP], &all[SHOWN]);
        send(s);
        if (frame == 0) landed(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 4) save(now->all[SHOWN], VK_IMAGE_LAYOUT_GENERAL, argv[4]);
    close_card();
}
