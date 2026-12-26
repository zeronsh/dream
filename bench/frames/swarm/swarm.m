#include "metal.h"
#include "swarm.metallib.h"

enum { SIDE = 512, CELLS = SIDE * SIDE, PART = 1024 };

static void run(id<MTLComputeCommandEncoder> work, id<MTLComputePipelineState> kernel, const id<MTLBuffer> __strong *rooms, uint32_t count, uint32_t threads, uint32_t each) {
    [work setComputePipelineState:kernel];
    for (uint32_t i = 0; i < count; i++) [work setBuffer:rooms[i] offset:0 atIndex:i];
    [work dispatchThreads:MTLSizeMake(threads, 1, 1) threadsPerThreadgroup:MTLSizeMake(each, 1, 1)];
}

int main(int argc, char **argv) {
    double begun = micros();
    uint32_t count = number(argc, argv, 1, 1000000), width = number(argc, argv, 2, 1920), height = number(argc, argv, 3, 1080), frames = number(argc, argv, 4, 600);
    @autoreleasepool { open_card(CODE, sizeof CODE); }
    id<MTLBuffer> particles = filled(NULL, count * 16), others = filled(NULL, count * 16), seats = filled(NULL, count * 8);
    id<MTLBuffer> counts = filled(NULL, CELLS * 4), starts = filled(NULL, CELLS * 4), sums = filled(NULL, CELLS / PART * 4), before = filled(NULL, CELLS / PART * 4);
    float (*first)[4] = particles.contents;
    for (uint32_t i = 0; i < count; i++) first[i][0] = next() * SIDE, first[i][1] = next() * SIDE;
    id<MTLTexture> shown = picture(width, height, MTLPixelFormatBGRA8Unorm, MTLTextureUsageRenderTarget);
    id<MTLComputePipelineState> zeroed = kernel(@"zeroed"), seated = kernel(@"seated"), summed = kernel(@"summed"), added = kernel(@"added"), spread = kernel(@"spread"), sorted = kernel(@"sorted"), pushed = kernel(@"pushed");
    id<MTLRenderPipelineState> sparks = drawing((Drawing){ @"spark", @"glow", shown.pixelFormat, 0, 2 });

    float w = (float)width, h = (float)height, view[4] = { fminf(h / w, 1), fminf(w / h, 1), 2 / w, 2 / h };
    struct { uint32_t count; float step; } given = { count, 1.0f / 120.0f };
    for (uint32_t frame = 0; frame < frames; frame++) @autoreleasepool {
        begin();
        id<MTLCommandBuffer> commands = list();
        id<MTLComputeCommandEncoder> work = [commands computeCommandEncoder];
        [work setThreadgroupMemoryLength:256 atIndex:0];
        [work setBytes:&given length:sizeof given atIndex:4];
        run(work, zeroed, (id<MTLBuffer>[]){ counts }, 1, CELLS / 4, 256);
        run(work, seated, (id<MTLBuffer>[]){ particles, seats, counts }, 3, count, 64);
        run(work, summed, (id<MTLBuffer>[]){ counts, sums }, 2, CELLS / 4, 256);
        run(work, added, (id<MTLBuffer>[]){ sums, before }, 2, CELLS / PART, 256);
        run(work, spread, (id<MTLBuffer>[]){ counts, before, starts }, 3, CELLS / 4, 256);
        run(work, sorted, (id<MTLBuffer>[]){ particles, seats, starts, others }, 4, count, 64);
        run(work, pushed, (id<MTLBuffer>[]){ others, counts, starts, particles }, 4, count, 64);
        [work endEncoding];
        MTLRenderPassDescriptor *plan = [MTLRenderPassDescriptor renderPassDescriptor];
        plan.colorAttachments[0].texture = shown;
        plan.colorAttachments[0].loadAction = MTLLoadActionClear;
        plan.colorAttachments[0].clearColor = MTLClearColorMake(0, 0, 0, 1);
        plan.colorAttachments[0].storeAction = MTLStoreActionStore;
        id<MTLRenderCommandEncoder> pass = [commands renderCommandEncoderWithDescriptor:plan];
        [pass setRenderPipelineState:sparks];
        [pass setVertexBuffer:particles offset:0 atIndex:0];
        [pass setVertexBytes:view length:sizeof view atIndex:1];
        [pass drawPrimitives:MTLPrimitiveTypeTriangle vertexStart:0 vertexCount:count * 3];
        [pass endEncoding];
        send(commands);
        if (frame == 0) finish_all(), printf("first %.0f\n", micros() - begun);
    }
    finish_all();
    if (argc > 5) save(shown, argv[5]);
}
