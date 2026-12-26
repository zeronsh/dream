#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <math.h>
#include <simd/simd.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define SLOTS 3

typedef struct { id<MTLBuffer> ring; uint8_t *at; } Slot;

static struct {
    id<MTLDevice> device;
    id<MTLCommandQueue> queue;
    id<MTLLibrary> library;
    dispatch_semaphore_t free;
    Slot slots[SLOTS];
    int at;
} card;

static double micros(void) { return (double)clock_gettime_nsec_np(CLOCK_UPTIME_RAW) / 1e3; }

static void check(id made, NSError *error) {
    if (made) return;
    fprintf(stderr, "Metal: %s\n", error ? error.localizedDescription.UTF8String : "nothing was made");
    exit(1);
}

static void open_card(const void *library, size_t bytes) {
    card.device = MTLCreateSystemDefaultDevice();
    if (!card.device) { puts("skipped: this machine has no GPU"); exit(0); }
    card.queue = [card.device newCommandQueue];
    card.free = dispatch_semaphore_create(SLOTS);
    NSError *error = nil;
    card.library = [card.device newLibraryWithData:dispatch_data_create(library, bytes, NULL, ^{}) error:&error];
    check(card.library, error);
}

static Slot *begin(void) {
    dispatch_semaphore_wait(card.free, DISPATCH_TIME_FOREVER);
    card.at = (card.at + 1) % SLOTS;
    return &card.slots[card.at];
}

static id<MTLCommandBuffer> list(void) { return [card.queue commandBufferWithUnretainedReferences]; }

static void send(id<MTLCommandBuffer> list) {
    dispatch_semaphore_t freed = card.free;
    [list addCompletedHandler:^(id<MTLCommandBuffer> done) {
        if (done.status == MTLCommandBufferStatusError) { fprintf(stderr, "the card stopped: %s\n", done.error.localizedDescription.UTF8String); exit(1); }
        dispatch_semaphore_signal(freed);
    }];
    [list commit];
}

static void finish_all(void) {
    for (int i = 0; i < SLOTS; i++) dispatch_semaphore_wait(card.free, DISPATCH_TIME_FOREVER);
    for (int i = 0; i < SLOTS; i++) dispatch_semaphore_signal(card.free);
}

__attribute__((unused)) static void reserve(Slot *s, size_t bytes) {
    if (s->ring.length >= bytes) return;
    s->ring = [card.device newBufferWithLength:bytes + bytes / 2 options:MTLResourceStorageModeShared | MTLResourceCPUCacheModeWriteCombined];
    s->at = s->ring.contents;
}

__attribute__((unused)) static id<MTLBuffer> filled(const void *from, size_t bytes) {
    return from ? [card.device newBufferWithBytes:from length:bytes options:MTLResourceStorageModeShared] : [card.device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
}

static MTLTextureDescriptor *plan_of(uint32_t width, uint32_t height, MTLPixelFormat format, MTLTextureUsage usage) {
    MTLTextureDescriptor *plan = [MTLTextureDescriptor texture2DDescriptorWithPixelFormat:format width:width height:height mipmapped:NO];
    plan.storageMode = MTLStorageModePrivate, plan.usage = usage;
    return plan;
}

__attribute__((unused)) static id<MTLTexture> picture(uint32_t width, uint32_t height, MTLPixelFormat format, MTLTextureUsage usage) {
    id<MTLTexture> made = [card.device newTextureWithDescriptor:plan_of(width, height, format, usage)];
    check(made, nil);
    return made;
}

static id<MTLFunction> function(NSString *name) {
    id<MTLFunction> made = [card.library newFunctionWithName:name];
    check(made, nil);
    return made;
}

__attribute__((unused)) static id<MTLComputePipelineState> kernel(NSString *name) {
    NSError *error = nil;
    id<MTLComputePipelineState> made = [card.device newComputePipelineStateWithFunction:function(name) error:&error];
    check(made, error);
    return made;
}

typedef struct { NSString *points, *colors; MTLPixelFormat color, depth; int blends; } Drawing;

__attribute__((unused)) static id<MTLRenderPipelineState> drawing(Drawing d) {
    MTLRenderPipelineDescriptor *plan = [MTLRenderPipelineDescriptor new];
    plan.vertexFunction = function(d.points);
    if (d.colors) plan.fragmentFunction = function(d.colors);
    plan.depthAttachmentPixelFormat = d.depth;
    MTLRenderPipelineColorAttachmentDescriptor *color = plan.colorAttachments[0];
    color.pixelFormat = d.color;
    if (d.blends) {
        color.blendingEnabled = YES;
        color.sourceRGBBlendFactor = d.blends == 3 ? MTLBlendFactorSourceAlpha : MTLBlendFactorOne;
        color.sourceAlphaBlendFactor = MTLBlendFactorOne;
        color.destinationRGBBlendFactor = color.destinationAlphaBlendFactor = d.blends == 2 ? MTLBlendFactorOne : MTLBlendFactorOneMinusSourceAlpha;
    }
    NSError *error = nil;
    id<MTLRenderPipelineState> made = [card.device newRenderPipelineStateWithDescriptor:plan error:&error];
    check(made, error);
    return made;
}

static void save(id<MTLTexture> p, const char *file) {
    size_t row = p.width * 4, bytes = row * p.height;
    id<MTLBuffer> out = [card.device newBufferWithLength:bytes options:MTLResourceStorageModeShared];
    id<MTLCommandBuffer> list = [card.queue commandBuffer];
    id<MTLBlitCommandEncoder> copy = [list blitCommandEncoder];
    [copy copyFromTexture:p sourceSlice:0 sourceLevel:0 sourceOrigin:MTLOriginMake(0, 0, 0) sourceSize:MTLSizeMake(p.width, p.height, 1) toBuffer:out destinationOffset:0 destinationBytesPerRow:row destinationBytesPerImage:bytes];
    [copy endEncoding];
    [list commit];
    [list waitUntilCompleted];
    FILE *f = fopen(file, "wb");
    fwrite(out.contents, 1, bytes, f);
    fclose(f);
}

static uint32_t number(int count, char **all, int at, uint32_t other) { return at < count ? (uint32_t)atoi(all[at]) : other; }

static uint32_t seed = 88172645;
static float next(void) {
    seed ^= seed << 13, seed ^= seed >> 17, seed ^= seed << 5;
    return (float)(seed >> 8) / 16777216.0f;
}
