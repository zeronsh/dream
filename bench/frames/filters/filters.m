#include "metal.h"
#include "filters.metallib.h"

enum { LEVELS = 5, SPAN = 30, PHOTO = 1024, FULL = 0, DOWN = 1, UP = DOWN + LEVELS, SHOWN = UP + LEVELS - 1, ALL };

typedef struct { id<MTLHeap> heap; id<MTLTexture> all[ALL]; } Set;

static uint32_t most(uint32_t a, uint32_t b) { return a > b ? a : b; }

static void make(Set *s, uint32_t width, uint32_t height) {
    MTLTextureDescriptor *plans[ALL];
    size_t bytes = 0;
    for (int i = 0; i < ALL; i++) {
        int level = i == FULL || i == SHOWN ? 0 : i < UP ? i - DOWN + 1 : i - UP + 1;
        plans[i] = plan_of(most(width >> level, 1), most(height >> level, 1), i == SHOWN ? MTLPixelFormatBGRA8Unorm : MTLPixelFormatRGBA16Float, MTLTextureUsageShaderWrite | (i == SHOWN ? 0 : MTLTextureUsageShaderRead));
        MTLSizeAndAlign needs = [card.device heapTextureSizeAndAlignWithDescriptor:plans[i]];
        bytes = (bytes + needs.align - 1) / needs.align * needs.align + needs.size;
        s->all[i] = nil;
    }
    if (bytes > s->heap.size) {
        MTLHeapDescriptor *plan = [MTLHeapDescriptor new];
        plan.size = bytes, plan.storageMode = MTLStorageModePrivate, plan.hazardTrackingMode = MTLHazardTrackingModeTracked;
        s->heap = [card.device newHeapWithDescriptor:plan];
        check(s->heap, nil);
    }
    for (int i = 0; i < ALL; i++) s->all[i] = [s->heap newTextureWithDescriptor:plans[i]], check(s->all[i], nil);
}

static id<MTLTexture> photo(void) {
    MTLTextureDescriptor *plan = plan_of(PHOTO, PHOTO, MTLPixelFormatBGRA8Unorm, MTLTextureUsageShaderRead);
    plan.storageMode = MTLStorageModeShared;
    id<MTLTexture> made = [card.device newTextureWithDescriptor:plan];
    uint8_t *all = malloc(PHOTO * PHOTO * 4), *to = all;
    for (uint32_t y = 0; y < PHOTO; y++)
        for (uint32_t x = 0; x < PHOTO; x++, to += 4) {
            float grain = next() * 40, base = (x / 64 + y / 64) % 5 == 0 ? 200 : 40, u = (float)x / PHOTO, v = (float)y / PHOTO;
            to[0] = (uint8_t)(base * (1 - u) + grain), to[1] = (uint8_t)(base * v + grain), to[2] = (uint8_t)(base * u + grain), to[3] = 255;
        }
    [made replaceRegion:MTLRegionMake2D(0, 0, PHOTO, PHOTO) mipmapLevel:0 withBytes:all bytesPerRow:PHOTO * 4];
    free(all);
    return made;
}

static void run(id<MTLComputeCommandEncoder> work, id<MTLTexture> from, id<MTLTexture> with, id<MTLTexture> to) {
    [work setTexture:from atIndex:0];
    if (with) [work setTexture:with atIndex:1];
    [work setTexture:to atIndex:2];
    [work dispatchThreads:MTLSizeMake(to.width, to.height, 1) threadsPerThreadgroup:MTLSizeMake(8, 8, 1)];
}

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t width = number(argc, argv, 1, 1920), height = number(argc, argv, 2, 1080), frames = number(argc, argv, 3, 600);
    @autoreleasepool { open_card(CODE, sizeof CODE); }
    id<MTLTexture> source = photo();
    id<MTLComputePipelineState> lifted = kernel(@"lifted"), halved = kernel(@"halved"), joined = kernel(@"joined"), finished = kernel(@"finished");
    static Set sets[2];
    Set *now = &sets[0];
    make(now, width, height);
    for (uint32_t frame = 0; frame < frames; frame++) @autoreleasepool {
        begin();
        if (frame > 0 && frame % SPAN == 0) {
            uint32_t parts = (uint32_t[]){ 4, 3, 2, 3 }[frame / SPAN % 4];
            now = now == sets ? sets + 1 : sets;
            make(now, width * parts / 4, height * parts / 4);
        }
        __strong id<MTLTexture> *all = now->all;
        float t = (float)(frame % 240) / 240.0f, given[3] = { t * 0.25f, 0.25f - t * 0.25f, 0.75f };
        id<MTLCommandBuffer> commands = list();
        id<MTLComputeCommandEncoder> work = [commands computeCommandEncoder];
        [work setComputePipelineState:lifted];
        [work setBytes:given length:sizeof given atIndex:0];
        run(work, source, nil, all[FULL]);
        [work setComputePipelineState:halved];
        for (int i = 0; i < LEVELS; i++) run(work, all[i ? DOWN + i - 1 : FULL], nil, all[DOWN + i]);
        [work setComputePipelineState:joined];
        for (int i = LEVELS - 2; i >= 0; i--) run(work, all[i == LEVELS - 2 ? DOWN + i + 1 : UP + i + 1], all[DOWN + i], all[UP + i]);
        [work setComputePipelineState:finished];
        run(work, all[FULL], all[UP], all[SHOWN]);
        [work endEncoding];
        send(commands);
        if (frame == 0) finish_all(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 4) save(now->all[SHOWN], argv[4]);
}
