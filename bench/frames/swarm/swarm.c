#include "../hand/card.h"
#include "swarm.spv.h"

enum { SIDE = 512, CELLS = SIDE * SIDE, PART = 1024 };

static uint32_t seed = 88172645;
static float next(void) {
    seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5;
    return (float)(seed >> 8) / 16777216.0f;
}

static void run(VkCommandBuffer list, VkPipelineLayout layout, VkPipeline kernel, const VkBuffer *rooms, uint32_t count, uint32_t groups) {
    Given g;
    g.count = 0;
    for (uint32_t i = 0; i < count; i++) give(&g, i, rooms[i], 0, VK_WHOLE_SIZE);
    push_given(list, VK_PIPELINE_BIND_POINT_COMPUTE, layout, &g);
    vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, kernel);
    vkCmdDispatch(list, groups, 1, 1);
}

static void then(VkCommandBuffer list, VkPipelineStageFlags2 other) {
    barrier(list, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT | other, VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT);
}

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t count = number(argc, argv, 1, 1000000), width = number(argc, argv, 2, 1920), height = number(argc, argv, 3, 1080), frames = number(argc, argv, 4, 600);
    open_card();
    float (*first)[4] = malloc(count * 16);
    for (uint32_t i = 0; i < count; i++) {
        first[i][0] = next() * SIDE, first[i][1] = next() * SIDE;
        first[i][2] = first[i][3] = 0;
    }
    const VkBufferUsageFlags S = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    Room particles = filled(first, count * 16, S), others = empty(count * 16, S), seats = empty(count * 8, S);
    Room counts = empty(CELLS * 4, S | VK_BUFFER_USAGE_TRANSFER_DST_BIT), starts = empty(CELLS * 4, S), sums = empty(CELLS / PART * 4, S), before = empty(CELLS / PART * 4, S);
    free(first);
    Picture shown = picture(width, height, VK_FORMAT_B8G8R8A8_UNORM, VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT);
    launch();

    const VkDescriptorType B = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    const VkShaderStageFlags AT_KERNEL = VK_SHADER_STAGE_COMPUTE_BIT, AT_POINTS = VK_SHADER_STAGE_VERTEX_BIT;
    VkPipelineLayout moves = layout((Place[]){ { 0, B, AT_KERNEL }, { 1, B, AT_KERNEL }, { 2, B, AT_KERNEL }, { 3, B, AT_KERNEL } }, 4, AT_KERNEL, 8);
    VkPipelineLayout draws = layout((Place[]){ { 0, B, AT_POINTS } }, 1, AT_POINTS, 16);
    VkPipeline seated = kernel(moves, CODE(seated_comp)), sorted = kernel(moves, CODE(sorted_comp)), pushed = kernel(moves, CODE(pushed_comp));
    card.whole_subgroups = 1;
    VkPipeline summed = kernel(moves, CODE(summed_comp)), added = kernel(moves, CODE(added_comp)), spread = kernel(moves, CODE(spread_comp));
    VkPipeline sparks = drawing((Drawing){ draws, CODE(spark_vert), CODE(glow_frag), shown.format, 0, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST, .blends = 2 });

    float w = (float)width, h = (float)height, view[4] = { fminf(h / w, 1), fminf(w / h, 1), 2 / w, 2 / h };
    struct { uint32_t count; float step; } given = { count, 1.0f / 120.0f };
    uint32_t each = (count + 63) / 64;
    for (uint32_t frame = 0; frame < frames; frame++) {
        Slot *s = begin();
        VkCommandBuffer list = s->list;
        barrier(list, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, 0, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT | VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, 0);
        vkCmdFillBuffer(list, counts.own, 0, VK_WHOLE_SIZE, 0);
        barrier(list, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT);
        vkCmdPushConstants(list, moves, AT_KERNEL, 0, sizeof given, &given);
        run(list, moves, seated, (VkBuffer[]){ particles.own, seats.own, counts.own }, 3, each);
        then(list, 0);
        run(list, moves, summed, (VkBuffer[]){ counts.own, sums.own }, 2, CELLS / PART);
        then(list, 0);
        run(list, moves, added, (VkBuffer[]){ sums.own, before.own }, 2, CELLS / PART / 256);
        then(list, 0);
        run(list, moves, spread, (VkBuffer[]){ counts.own, before.own, starts.own }, 3, CELLS / PART);
        then(list, 0);
        run(list, moves, sorted, (VkBuffer[]){ particles.own, seats.own, starts.own, others.own }, 4, each);
        then(list, VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT);
        run(list, moves, pushed, (VkBuffer[]){ others.own, counts.own, starts.own, particles.own }, 4, each);
        VkMemoryBarrier2 moved = { VK_STRUCTURE_TYPE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT | VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT };
        VkImageMemoryBarrier2 target = { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT | VK_ACCESS_2_COLOR_ATTACHMENT_READ_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, shown.own, { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } };
        vkCmdPipelineBarrier2(list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .memoryBarrierCount = 1, .pMemoryBarriers = &moved, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &target });
        draw_into(list, &shown, (float[4]){ 0, 0, 0, 1 }, NULL, 0, 0);
        Given g;
        g.count = 0;
        give(&g, 0, particles.own, 0, VK_WHOLE_SIZE);
        push_given(list, VK_PIPELINE_BIND_POINT_GRAPHICS, draws, &g);
        vkCmdPushConstants(list, draws, AT_POINTS, 0, sizeof view, view);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_GRAPHICS, sparks);
        vkCmdDraw(list, count * 3, 1, 0, 0);
        vkCmdEndRendering(list);
        send(s);
        if (frame == 0) landed(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 5) save(shown, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, argv[5]);
    close_card();
}
