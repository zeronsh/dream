#include "../hand/card.h"
#include "damage.spv.h"

enum { TILE = 32, CLIPS = 256 };

typedef struct { float x, y, half_x, half_y, radius; uint32_t clip, color, unused; } Shape;
typedef struct { float x, y, half_x, half_y; } Clip;
typedef struct { uint32_t shape, tile; } Piece;
typedef struct { uint32_t *all, len, cap; } List;

static uint32_t seed = 88172645;
static float next(void) {
    seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5;
    return (float)(seed >> 8) / 16777216.0f;
}

static struct { uint32_t across, down, now, *marks; List *tiles, changed; } sheet;

static void grow(List *l) {
    if (l->len < l->cap) return;
    l->cap = l->cap ? l->cap * 2 : 4;
    l->all = realloc(l->all, l->cap * 4);
}

static uint32_t place(float at, uint32_t count) {
    uint32_t i = (uint32_t)(fmaxf(at, 0) / TILE);
    return i < count - 1 ? i : count - 1;
}

static uint32_t below(const List *l, uint32_t index) {
    uint32_t low = 0, high = l->len;
    while (low < high) {
        uint32_t middle = (low + high) / 2;
        if (l->all[middle] < index) low = middle + 1;
        else high = middle;
    }
    return low;
}

static void change(uint32_t index, const Shape *s, int is_new) {
    uint32_t left = place(s->x - s->half_x - 1, sheet.across), right = place(s->x + s->half_x + 1, sheet.across);
    uint32_t top = place(s->y - s->half_y - 1, sheet.down), bottom = place(s->y + s->half_y + 1, sheet.down);
    for (uint32_t y = top; y <= bottom; y++)
        for (uint32_t x = left; x <= right; x++) {
            uint32_t tile = y * sheet.across + x;
            List *l = &sheet.tiles[tile];
            uint32_t at = below(l, index);
            if (is_new) {
                grow(l);
                memmove(l->all + at + 1, l->all + at, (l->len++ - at) * 4);
                l->all[at] = index;
            } else {
                memmove(l->all + at, l->all + at + 1, (--l->len - at) * 4);
            }
            if (sheet.marks[tile] == sheet.now) continue;
            sheet.marks[tile] = sheet.now;
            grow(&sheet.changed);
            sheet.changed.all[sheet.changed.len++] = tile;
        }
}

static void again(void) { sheet.now++, sheet.changed.len = 0; }

static uint32_t piece_count(void) {
    uint32_t count = sheet.changed.len;
    for (uint32_t i = 0; i < sheet.changed.len; i++) count += sheet.tiles[sheet.changed.all[i]].len;
    return count;
}

static void pieces(Piece *all) {
    uint32_t count = 0;
    for (uint32_t i = 0; i < sheet.changed.len; i++) {
        uint32_t tile = sheet.changed.all[i], at = tile % sheet.across | tile / sheet.across << 16;
        const List *l = &sheet.tiles[tile];
        all[count++] = (Piece){ UINT32_MAX, at };
        for (uint32_t k = 0; k < l->len; k++) all[count++] = (Piece){ l->all[k], at };
    }
}

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t count = number(argc, argv, 1, 40000), width = number(argc, argv, 2, 1920), height = number(argc, argv, 3, 1080), frames = number(argc, argv, 4, 600), moves = number(argc, argv, 6, 40);
    open_card();
    float w = (float)width, h = (float)height;
    Clip clips[CLIPS];
    for (int i = 0; i < CLIPS; i++) {
        clips[i].x = next() * w, clips[i].y = next() * h;
        clips[i].half_x = 60 + next() * 200, clips[i].half_y = 60 + next() * 200;
    }
    sheet.across = (width + TILE - 1) / TILE, sheet.down = (height + TILE - 1) / TILE;
    sheet.tiles = calloc(sheet.across * sheet.down, sizeof(List)), sheet.marks = calloc(sheet.across * sheet.down, 4);
    Shape *all = malloc(count * sizeof(Shape));
    again();
    for (uint32_t i = 0; i < count; i++) {
        Shape s = { .clip = (uint32_t)(next() * CLIPS) };
        Clip k = clips[s.clip];
        s.x = k.x + (next() * 2 - 1) * k.half_x, s.y = k.y + (next() * 2 - 1) * k.half_y;
        s.half_x = 3 + next() * 12, s.half_y = 3 + next() * 12;
        s.radius = next() * fminf(s.half_x, s.half_y);
        s.color = (uint32_t)(next() * 16777215.0f) | (100 + i % 156) << 24;
        change(i, &s, 1);
        all[i] = s;
    }
    const VkBufferUsageFlags S = VK_BUFFER_USAGE_STORAGE_BUFFER_BIT;
    Room shapes = filled(all, count * sizeof(Shape), S), held = filled(clips, sizeof clips, S);
    Picture shown = picture(width, height, VK_FORMAT_B8G8R8A8_UNORM, VK_IMAGE_USAGE_COLOR_ATTACHMENT_BIT | VK_IMAGE_USAGE_TRANSFER_SRC_BIT);
    launch();

    const VkDescriptorType B = VK_DESCRIPTOR_TYPE_STORAGE_BUFFER;
    const VkShaderStageFlags AT_POINTS = VK_SHADER_STAGE_VERTEX_BIT, BOTH = AT_POINTS | VK_SHADER_STAGE_FRAGMENT_BIT;
    VkPipelineLayout draws = layout((Place[]){ { 0, B, AT_POINTS }, { 1, B, BOTH }, { 2, B, BOTH } }, 3, AT_POINTS, 8);
    VkPipeline drawn = drawing((Drawing){ draws, CODE(piece_vert), CODE(colored_frag), shown.format, 0, VK_PRIMITIVE_TOPOLOGY_TRIANGLE_STRIP, .blends = 3 });

    float scale[2] = { 2 / w, 2 / h };
    VkBufferCopy *parts = malloc((moves + 1) * sizeof *parts);
    for (uint32_t frame = 0; frame < frames; frame++) {
        Slot *s = begin();
        VkCommandBuffer list = s->list;
        uint32_t kept = 0;
        if (frame > 0 && moves > 0) {
            again();
            for (uint32_t n = 0; n < moves; n++) {
                uint32_t i = (uint32_t)(next() * (float)count);
                change(i, &all[i], 0);
                all[i].x += (next() * 2 - 1) * 20, all[i].y += (next() * 2 - 1) * 20;
                all[i].color = (uint32_t)(next() * 16777215.0f) | (all[i].color & 0xff000000);
                change(i, &all[i], 1);
                parts[n].dstOffset = i * sizeof(Shape), parts[n].size = sizeof(Shape);
            }
            for (uint32_t n = 0; n < moves; n++) {
                uint32_t k = 0;
                while (k < kept && parts[k].dstOffset != parts[n].dstOffset) k++;
                if (k == kept) parts[kept++] = parts[n];
            }
        }
        uint32_t copies = piece_count();
        size_t at = (kept * sizeof(Shape) + 255) & ~(size_t)255;
        reserve(s, at + copies * sizeof(Piece));
        pieces((Piece *)((char *)s->ring.at + at));
        if (kept > 0) {
            Shape *to = s->ring.at;
            for (uint32_t n = 0; n < kept; n++) to[n] = all[parts[n].dstOffset / sizeof(Shape)], parts[n].srcOffset = n * sizeof(Shape);
            barrier(list, VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT | VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT, 0, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT);
            vkCmdCopyBuffer(list, s->ring.own, shapes.own, kept, parts);
        }
        VkMemoryBarrier2 wrote = { VK_STRUCTURE_TYPE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_ALL_TRANSFER_BIT, VK_ACCESS_2_TRANSFER_WRITE_BIT, VK_PIPELINE_STAGE_2_VERTEX_SHADER_BIT | VK_PIPELINE_STAGE_2_FRAGMENT_SHADER_BIT, VK_ACCESS_2_SHADER_STORAGE_READ_BIT };
        VkImageMemoryBarrier2 target = { VK_STRUCTURE_TYPE_IMAGE_MEMORY_BARRIER_2, NULL, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT, VK_PIPELINE_STAGE_2_COLOR_ATTACHMENT_OUTPUT_BIT, VK_ACCESS_2_COLOR_ATTACHMENT_WRITE_BIT | VK_ACCESS_2_COLOR_ATTACHMENT_READ_BIT, frame ? VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL : VK_IMAGE_LAYOUT_UNDEFINED, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, VK_QUEUE_FAMILY_IGNORED, VK_QUEUE_FAMILY_IGNORED, shown.own, { VK_IMAGE_ASPECT_COLOR_BIT, 0, 1, 0, 1 } };
        vkCmdPipelineBarrier2(list, &(VkDependencyInfo){ VK_STRUCTURE_TYPE_DEPENDENCY_INFO, .memoryBarrierCount = 1, .pMemoryBarriers = &wrote, .imageMemoryBarrierCount = 1, .pImageMemoryBarriers = &target });
        draw_into(list, &shown, NULL, NULL, 0, 0);
        Given g;
        g.count = 0;
        give(&g, 0, s->ring.own, at, copies * sizeof(Piece)), give(&g, 1, shapes.own, 0, VK_WHOLE_SIZE), give(&g, 2, held.own, 0, VK_WHOLE_SIZE);
        push_given(list, VK_PIPELINE_BIND_POINT_GRAPHICS, draws, &g);
        vkCmdPushConstants(list, draws, AT_POINTS, 0, sizeof scale, scale);
        vkCmdBindPipeline(list, VK_PIPELINE_BIND_POINT_GRAPHICS, drawn);
        vkCmdDraw(list, 4, copies, 0, 0);
        vkCmdEndRendering(list);
        send(s);
        if (frame == 0) landed(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 5) save(shown, VK_IMAGE_LAYOUT_COLOR_ATTACHMENT_OPTIMAL, argv[5]);
    close_card();
}
