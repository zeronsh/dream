#include "../hand/card.h"
#include "scene.spv.h"

typedef struct { float x, y, z, size, u, v, w; uint32_t color; } Object;
typedef struct { uint32_t first, count; } Mesh;
typedef struct { float x, y, z; } V;

static V cross(V a, V b) { return (V){ a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x }; }
static float dot(V a, V b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static V unit(V a) { float n = sqrtf(dot(a, a)); return (V){ a.x / n, a.y / n, a.z / n }; }
static void row(float *to, V axis, V from, float by, float shift) {
    to[0] = axis.x * by, to[1] = axis.y * by, to[2] = axis.z * by, to[3] = shift - dot(axis, from) * by;
}

static float corners[4096][4];
static uint32_t indices[8192], corner_count, index_count;

static Mesh balls(uint32_t n) {
    uint32_t first = index_count;
    for (uint32_t face = 0; face < 8; face++) {
        float x = face & 1 ? -1 : 1, y = face & 2 ? -1 : 1, z = face & 4 ? -1 : 1;
        uint32_t start = corner_count;
        for (uint32_t i = 0; i <= n; i++)
            for (uint32_t j = 0; j <= n - i; j++) {
                V p = unit((V){ (float)i * x, (float)j * y, (float)(n - i - j) * z });
                memcpy(corners[corner_count++], &(float[4]){ p.x, p.y, p.z, 0 }, 16);
            }
        int turns = (face ^ face >> 1 ^ face >> 2) & 1;
        for (uint32_t i = 0; i < n; i++)
            for (uint32_t j = 0; j < n - i; j++) {
                uint32_t a = start + i * (2 * n + 3 - i) / 2 + j, b = start + (i + 1) * (2 * n + 2 - i) / 2 + j, c = a + 1, d = b + 1;
                uint32_t one[3] = { a, turns ? c : b, turns ? b : c }, two[3] = { b, turns ? c : d, turns ? d : c };
                memcpy(indices + index_count, one, 12), index_count += 3;
                if (j + 1 < n - i) memcpy(indices + index_count, two, 12), index_count += 3;
            }
    }
    return (Mesh){ first, index_count - first };
}

static uint32_t seed = 88172645;
static float next(void) {
    seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5;
    return (float)(seed >> 8) / 16777216.0f;
}

typedef struct { float right[4], up[4], ahead[4], sides[4], sun_right[4], sun_up[4], step, far, shade; uint32_t count; } Moved;
typedef struct { float right[4], up[4], ahead[4], lens[4], sun_right[4], sun_up[4], sun_ahead[4], sun[3], texel; } Drawn;

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t count = number(argc, argv, 1, 100000), width = number(argc, argv, 2, 1920), height = number(argc, argv, 3, 1080), frames = number(argc, argv, 4, 600), shadows = 2048;
    open_card();
    Mesh meshes[4] = { balls(8), balls(4), balls(2), balls(1) };
    Object *things = malloc(count * sizeof(Object));
    for (uint32_t i = 0; i < count; i++) {
        Object *o = &things[i];
        o->x = (next() * 2 - 1) * 120, o->y = (next() * 2 - 1) * 20, o->z = (next() * 2 - 1) * 120;
        o->size = 0.3f + 0.9f * next();
        o->u = (next() * 2 - 1) * 6, o->v = (next() * 2 - 1) * 6, o->w = (next() * 2 - 1) * 6;
        o->color = (uint32_t)(next() * 16777215.0f);
    }
    uint32_t plans[74];
    for (uint32_t i = 0; i < 4; i++) memcpy(plans + i * 5, (uint32_t[5]){ meshes[i].count, 0, meshes[i].first, 0, i * count }, 20);
    for (uint32_t i = 0; i < 2; i++) memcpy(plans + 64 + i * 5, (uint32_t[5]){ meshes[i + 2].count, 0, meshes[i + 2].first, 0, i * count }, 20);
    const VkBufferUsageFlags S = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT, I = VK_BUFFER_USAGE_INDIRECT_BUFFER_BIT;
    Room corner_room = filled(corners, corner_count * 16, S), index_room = filled(indices, index_count * 4, VK_BUFFER_USAGE_INDEX_BUFFER_BIT);
    Room objects = filled(things, count * sizeof(Object), S), seen = empty(count * 16, S), cast = empty(count * 8, S);
    Room draws = empty(512, S | I | VK_BUFFER_USAGE_TRANSFER_DST_BIT), plain = filled(plans, sizeof plans, 0);
    free(things);
    Picture shown = picture(width, height, VK_FORMAT_B8G8R8A8_UNORM, VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT);
    Picture depths = picture(width, height, VK_FORMAT_D32_SFLOAT, VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT);
    Picture shades = picture(shadows, shadows, VK_FORMAT_D32_SFLOAT, VK_IMAGE_USAGE_DEPTH_STENCIL_ATTACHMENT_BIT | VK_IMAGE_USAGE_SAMPLED_BIT);
    launch();

    VkSamplerCreateInfo plan = { VK_STRUCTURE_TYPE_SAMPLER_CREATE_INFO, .magFilter = VK_FILTER_LINEAR, .minFilter = VK_FILTER_LINEAR, .addressModeU = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .addressModeV = VK_SAMPLER_ADDRESS_MODE_CLAMP_TO_EDGE, .compareEnable = 1, .compareOp = VK_COMPARE_OP_LESS_OR_EQUAL };
    VkSampler sampler;
    DO(vkCreateSampler(card.device, &plan, NULL, &sampler));
    const VkDescriptorType B = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    const VkShaderStageFlags AT_POINTS = VK_SHADER_STAGE_VERTEX_BIT, AT_COLORS = VK_SHADER_STAGE_FRAGMENT_BIT, AT_KERNEL = VK_SHADER_STAGE_COMPUTE_BIT;
    VkPipelineLayout moves = layout((Place[]){ { 0, B, AT_KERNEL }, { 1, B, AT_KERNEL }, { 2, B, AT_KERNEL }, { 3, B, AT_KERNEL }, { 4, B, AT_KERNEL } }, 5, AT_KERNEL, sizeof(Moved));
    VkPipelineLayout draw = layout((Place[]){ { 0, B, AT_POINTS }, { 1, B, AT_POINTS }, { 2, B, AT_POINTS }, { 3, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, AT_COLORS, sampler } }, 4, AT_POINTS | AT_COLORS, sizeof(Drawn));
    VkPipeline step = kernel(moves, CODE(step_comp));
    VkPipeline casting = drawing((Drawing){ draw, CODE(cast_vert), .depth = VK_FORMAT_D32_SFLOAT, .shape = VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST, .culls = 1, .tests_depth = 1, .writes_depth = 1 });
    VkPipeline balling = drawing((Drawing){ draw, CODE(ball_vert), CODE(lit_frag), shown.format, VK_FORMAT_D32_SFLOAT, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_LIST, .culls = 1, .tests_depth = 1, .writes_depth = 1 });
    VkPipeline grounding = drawing((Drawing){ draw, CODE(ground_vert), CODE(lit_frag), shown.format, VK_FORMAT_D32_SFLOAT, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP, .tests_depth = 1, .writes_depth = 1 });

    float far = 400, flat = 0.5f, wide = 60;
    float lens[4] = { 1.5f * (float)height / (float)width, 1.5f, far / (far - flat), -far * flat / (far - flat) };
    float across = sqrtf(1 + lens[0] * lens[0]), high = sqrtf(1 + lens[1] * lens[1]);
    for (uint32_t frame = 0; frame < frames; frame++) {
        float u = (float)(frame % 240) / 240.0f;
        V up = { 0, 1, 0 }, from = { -60 + 120 * u, 12, 60 - 30 * u };
        V ahead = unit((V){ 0 - from.x, -4 - from.y, 0 - from.z }), right = unit(cross(ahead, up)), top = cross(right, ahead);
        V down = unit((V){ 0.5f, -0.8f, 0.3f }), side = unit(cross(down, up)), over = cross(side, down);
        V middle = { from.x + ahead.x * 50, from.y + ahead.y * 50, from.z + ahead.z * 50 };
        Drawn drawn = { .texel = 1.0f / (float)shadows };
        row(drawn.right, right, from, 1, 0), row(drawn.up, top, from, 1, 0), row(drawn.ahead, ahead, from, 1, 0);
        row(drawn.sun_right, side, middle, 1 / wide, 0), row(drawn.sun_up, over, middle, 1 / wide, 0), row(drawn.sun_ahead, down, middle, 1 / 300.0f, 0.5f);
        memcpy(drawn.lens, lens, 16), memcpy(drawn.sun, &down, 12);
        Moved moved = { .sides = { lens[0] / across, 1 / across, lens[1] / high, 1 / high }, .step = 1.0f / 60.0f, .far = far, .shade = 1 / wide, .count = count };
        memcpy(moved.right, drawn.right, 48), memcpy(moved.sun_right, drawn.sun_right, 32);

        Slot *s = begin();
        VkCommandBuffer list = s->list;
        barrier(list, VK_PIPELINE_STAGE_2_DRAW_INDIRECT_BIT | VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT, 0, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT | VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, 0);
        vkCmdCopyBuffer(list, plain.own, draws.own, 1, &(VkBufferCopy){ .size = sizeof plans });
        barrier(list, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT);
        Given g;
        g.count = 0;
        give(&g, 0, objects.own, 0, VK_WHOLE_SIZE), give(&g, 1, draws.own, 0, 256), give(&g, 2, draws.own, 256, 256), give(&g, 3, seen.own, 0, VK_WHOLE_SIZE), give(&g, 4, cast.own, 0, VK_WHOLE_SIZE);
        push_given(list, VK_PIPELINE_BIND_POINT_COMPUTE, moves, &g);
        vkCmdPushConstants(list, moves, AT_KERNEL, 0, sizeof moved, &moved);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_COMPUTE, step);
        vkCmdDispatch(list, (count + 63) / 64, 1, 1);
        barrier(list, VK_PIPELINE_STAGE_2_COMPUTE_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_WRITE_BIT, VK_PIPELINE_STAGE_2_DRAW_INDIRECT_BIT | VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT, VK_ACCESS_2_INDIRECT_COMMAND_READ_BIT | VK_ACCESS_2_SHADER_STORAGE_READ_BIT);

        VkImageMemoryBarrier2 turns[3] = {
            { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT, 0, VK_PIPELINE_STAGE_2_EARLY_FRAGMENT_TESTS_BIT | VK_PIPELINE_STAGE_2_LATE_FRAGMENT_TESTS_BIT, VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_WRITE_BIT | VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_READ_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, shades.own, { VK_IMAGE_ASPECT_DEPTH_BIT, 0, 1, 0, 1 } },
            { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_EARLY_FRAGMENT_TESTS_BIT | VK_PIPELINE_STAGE_2_LATE_FRAGMENT_TESTS_BIT, VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_WRITE_BIT, VK_PIPELINE_STAGE_2_EARLY_FRAGMENT_TESTS_BIT | VK_PIPELINE_STAGE_2_LATE_FRAGMENT_TESTS_BIT, VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_WRITE_BIT | VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_READ_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, depths.own, { VK_IMAGE_ASPECT_DEPTH_BIT, 0, 1, 0, 1 } },
            { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT, VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, shown.own, { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } },
        };
        vkCmdPipelineBarrier2(list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 3, .pImageMemoryBarriers = turns });
        draw_into(list, NULL, NULL, &shades, VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL, 1);
        g.count = 0;
        give(&g, 0, corner_room.own, 0, VK_WHOLE_SIZE), give(&g, 1, cast.own, 0, VK_WHOLE_SIZE), give(&g, 2, objects.own, 0, VK_WHOLE_SIZE);
        push_given(list, VK_PIPELINE_BIND_POINT_GRAPHICS, draw, &g);
        vkCmdPushConstants(list, draw, AT_POINTS | AT_COLORS, 0, 112, &drawn);
        vkCmdBindIndexBuffer(list, index_room.own, 0, VK_INDEX_TYPE_UINT32);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_GRAPHICS, casting);
        vkCmdDrawIndexedIndirect(list, draws.own, 256, 2, 20);
        vkCmdEndRendering(list);

        VkImageMemoryBarrier2 read = { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_EARLY_FRAGMENT_TESTS_BIT | VK_PIPELINE_STAGE_2_LATE_FRAGMENT_TESTS_BIT, VK_ACCESS_2_DEPTH_STENCIL_ATTACHMENT_WRITE_BIT, VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT, VK_ACCESS_2_SHADER_SAMPLED_READ_BIT, VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, shades.own, { VK_IMAGE_ASPECT_DEPTH_BIT, 0, 1, 0, 1 } };
        vkCmdPipelineBarrier2(list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &read });
        draw_into(list, &shown, (float[4]){ 0.4f, 0.6f, 0.9f, 1 }, &depths, VK_IMAGE_LAYOUT_DEPTH_ATTACHMENT_OPTIMAL, 0);
        g.count = 0;
        give(&g, 1, seen.own, 0, VK_WHOLE_SIZE), show(&g, 3, VK_DESCRIPTOR_TYPE_COMBINED_IMAGE_SAMPLER, shades.view, VK_IMAGE_LAYOUT_SHADER_READ_ONLY_OPTIMAL);
        push_given(list, VK_PIPELINE_BIND_POINT_GRAPHICS, draw, &g);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_GRAPHICS, balling);
        vkCmdPushConstants(list, draw, AT_POINTS | AT_COLORS, 112, 16, drawn.sun);
        vkCmdDrawIndexedIndirect(list, draws.own, 0, 4, 20);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_GRAPHICS, grounding);
        vkCmdDraw(list, 4, 1, 0, 0);
        vkCmdEndRendering(list);
        send(s);
        if (frame == 0) landed(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 5) save(shown, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, argv[5]);
    close_card();
}
