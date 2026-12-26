#include "metal.h"
#include "scene.metallib.h"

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

typedef struct { float right[4], up[4], ahead[4], sides[4], sun_right[4], sun_up[4], step, far, shade; uint32_t count; } Moved;
typedef struct { float right[4], up[4], ahead[4], lens[4], sun_right[4], sun_up[4], sun_ahead[4], sun[3], texel; } Drawn;

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t count = number(argc, argv, 1, 100000), width = number(argc, argv, 2, 1920), height = number(argc, argv, 3, 1080), frames = number(argc, argv, 4, 600), shadows = 2048;
    @autoreleasepool { open_card(CODE, sizeof CODE); }
    Mesh meshes[4] = { balls(8), balls(4), balls(2), balls(1) };
    Object *things = malloc(count * sizeof(Object));
    for (uint32_t i = 0; i < count; i++) {
        Object *o = &things[i];
        o->x = (next() * 2 - 1) * 120, o->y = (next() * 2 - 1) * 20, o->z = (next() * 2 - 1) * 120;
        o->size = 0.3f + 0.9f * next();
        o->u = (next() * 2 - 1) * 6, o->v = (next() * 2 - 1) * 6, o->w = (next() * 2 - 1) * 6;
        o->color = (uint32_t)(next() * 16777215.0f);
    }
    uint32_t near[4][5], dark[2][5];
    for (uint32_t i = 0; i < 4; i++) memcpy(near[i], (uint32_t[5]){ meshes[i].count, 0, meshes[i].first, 0, i * count }, 20);
    for (uint32_t i = 0; i < 2; i++) memcpy(dark[i], (uint32_t[5]){ meshes[i + 2].count, 0, meshes[i + 2].first, 0, i * count }, 20);
    id<MTLBuffer> corner_room = filled(corners, corner_count * 16), index_room = filled(indices, index_count * 4);
    id<MTLBuffer> objects = filled(things, count * sizeof(Object)), seen = filled(NULL, count * 16), cast = filled(NULL, count * 8);
    free(things);
    id<MTLTexture> shown = picture(width, height, MTLPixelFormatBGRA8Unorm, MTLTextureUsageRenderTarget);
    id<MTLTexture> shades = picture(shadows, shadows, MTLPixelFormatDepth32Float, MTLTextureUsageRenderTarget | MTLTextureUsageShaderRead);
    MTLTextureDescriptor *passing = plan_of(width, height, MTLPixelFormatDepth32Float, MTLTextureUsageRenderTarget);
    passing.storageMode = MTLStorageModeMemoryless;
    id<MTLTexture> depths = [card.device newTextureWithDescriptor:passing];
    id<MTLComputePipelineState> step = kernel(@"step_");
    id<MTLRenderPipelineState> casting = drawing((Drawing){ @"cast", nil, 0, MTLPixelFormatDepth32Float, 0 });
    id<MTLRenderPipelineState> balling = drawing((Drawing){ @"ball", @"lit", shown.pixelFormat, MTLPixelFormatDepth32Float, 0 });
    id<MTLRenderPipelineState> grounding = drawing((Drawing){ @"ground", @"lit", shown.pixelFormat, MTLPixelFormatDepth32Float, 0 });
    MTLDepthStencilDescriptor *nearer = [MTLDepthStencilDescriptor new];
    nearer.depthCompareFunction = MTLCompareFunctionLess, nearer.depthWriteEnabled = YES;
    id<MTLDepthStencilState> tests = [card.device newDepthStencilStateWithDescriptor:nearer];

    float far = 400, flat = 0.5f, wide = 60;
    float lens[4] = { 1.5f * (float)height / (float)width, 1.5f, far / (far - flat), -far * flat / (far - flat) };
    float across = sqrtf(1 + lens[0] * lens[0]), high = sqrtf(1 + lens[1] * lens[1]);
    for (uint32_t frame = 0; frame < frames; frame++) @autoreleasepool {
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
        const size_t nears = 0, darks = 256;
        reserve(s, 512);
        memcpy(s->at + nears, near, sizeof near), memcpy(s->at + darks, dark, sizeof dark);
        id<MTLCommandBuffer> commands = list();
        id<MTLComputeCommandEncoder> work = [commands computeCommandEncoder];
        [work setComputePipelineState:step];
        [work setBuffer:objects offset:0 atIndex:0];
        [work setBuffer:s->ring offset:nears atIndex:1];
        [work setBuffer:s->ring offset:darks atIndex:2];
        [work setBuffer:seen offset:0 atIndex:3];
        [work setBuffer:cast offset:0 atIndex:4];
        [work setBytes:&moved length:sizeof moved atIndex:5];
        [work dispatchThreads:MTLSizeMake(count, 1, 1) threadsPerThreadgroup:MTLSizeMake(64, 1, 1)];
        [work endEncoding];

        MTLRenderPassDescriptor *plan = [MTLRenderPassDescriptor renderPassDescriptor];
        plan.depthAttachment.texture = shades;
        plan.depthAttachment.loadAction = MTLLoadActionClear;
        plan.depthAttachment.storeAction = MTLStoreActionStore;
        id<MTLRenderCommandEncoder> pass = [commands renderCommandEncoderWithDescriptor:plan];
        [pass setRenderPipelineState:casting];
        [pass setDepthStencilState:tests];
        [pass setCullMode:MTLCullModeBack];
        [pass setFrontFacingWinding:MTLWindingCounterClockwise];
        [pass setVertexBuffer:corner_room offset:0 atIndex:0];
        [pass setVertexBuffer:cast offset:0 atIndex:1];
        [pass setVertexBuffer:objects offset:0 atIndex:2];
        [pass setVertexBytes:&drawn length:112 atIndex:3];
        for (int i = 0; i < 2; i++) [pass drawIndexedPrimitives:MTLPrimitiveTypeTriangle indexType:MTLIndexTypeUInt32 indexBuffer:index_room indexBufferOffset:0 indirectBuffer:s->ring indirectBufferOffset:darks + i * 20];
        [pass endEncoding];

        plan = [MTLRenderPassDescriptor renderPassDescriptor];
        plan.colorAttachments[0].texture = shown;
        plan.colorAttachments[0].loadAction = MTLLoadActionClear;
        plan.colorAttachments[0].clearColor = MTLClearColorMake(0.4, 0.6, 0.9, 1);
        plan.colorAttachments[0].storeAction = MTLStoreActionStore;
        plan.depthAttachment.texture = depths;
        plan.depthAttachment.loadAction = MTLLoadActionClear;
        plan.depthAttachment.storeAction = MTLStoreActionDontCare;
        pass = [commands renderCommandEncoderWithDescriptor:plan];
        [pass setRenderPipelineState:balling];
        [pass setDepthStencilState:tests];
        [pass setCullMode:MTLCullModeBack];
        [pass setFrontFacingWinding:MTLWindingCounterClockwise];
        [pass setVertexBuffer:corner_room offset:0 atIndex:0];
        [pass setVertexBuffer:seen offset:0 atIndex:1];
        [pass setVertexBuffer:objects offset:0 atIndex:2];
        [pass setVertexBytes:&drawn length:112 atIndex:3];
        [pass setFragmentBytes:drawn.sun length:16 atIndex:0];
        [pass setFragmentTexture:shades atIndex:0];
        for (int i = 0; i < 4; i++) [pass drawIndexedPrimitives:MTLPrimitiveTypeTriangle indexType:MTLIndexTypeUInt32 indexBuffer:index_room indexBufferOffset:0 indirectBuffer:s->ring indirectBufferOffset:nears + i * 20];
        [pass setRenderPipelineState:grounding];
        [pass setCullMode:MTLCullModeNone];
        [pass drawPrimitives:MTLPrimitiveTypeTriangleStrip vertexStart:0 vertexCount:4];
        [pass endEncoding];
        send(commands);
        if (frame == 0) finish_all(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 5) save(shown, argv[5]);
}
