#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#import <unistd.h>

static bool take(void *to, size_t size) { return fread(to, 1, size, stdin) == size; }

int main(void) {
    setvbuf(stdout, NULL, _IOFBF, 1 << 20);
    id<MTLDevice> device = MTLCreateSystemDefaultDevice();
    id<MTLCommandQueue> queue = [device newCommandQueue];
    putchar(device && queue ? 1 : 0);
    fflush(stdout);
    if (!queue) return 1;
    for (;;) @autoreleasepool {
        uint32_t head[8];
        if (!take(head, sizeof head)) return 0;
        alarm(10);
        size_t length = head[0] * 4ul;
        NSMutableData *code = [NSMutableData dataWithLength:length], *given = [NSMutableData dataWithLength:MAX(head[4], 16)];
        take(code.mutableBytes, length);
        take(given.mutableBytes, head[4]);
        id<MTLBuffer> buffers[3];
        for (int i = 0; i < 3; i++) {
            buffers[i] = [device newBufferWithLength:MAX(head[5 + i], 16) options:MTLResourceStorageModeShared];
            take(buffers[i].contents, head[5 + i]);
        }
        NSError *error = nil;
        MTLCompileOptions *options = [MTLCompileOptions new];
        options.mathMode = MTLMathModeSafe;
        options.mathFloatingPointFunctions = MTLMathFloatingPointFunctionsPrecise;
        id<MTLLibrary> library = [device newLibraryWithSource:[[NSString alloc] initWithData:code encoding:NSUTF8StringEncoding] options:options error:&error];
        id<MTLComputePipelineState> pipeline = library ? [device newComputePipelineStateWithFunction:[library newFunctionWithName:@"shader"] error:&error] : nil;
        if (pipeline) {
            id<MTLCommandBuffer> commands = [queue commandBuffer];
            id<MTLComputeCommandEncoder> pass = [commands computeCommandEncoder];
            [pass setComputePipelineState:pipeline];
            for (int i = 0; i < 3; i++) [pass setBuffer:buffers[i] offset:0 atIndex:i];
            [pass setBytes:given.bytes length:given.length atIndex:3];
            [pass dispatchThreads:MTLSizeMake(head[1], head[2], head[3]) threadsPerThreadgroup:MTLSizeMake(1, 1, 1)];
            [pass endEncoding];
            [commands commit];
            [commands waitUntilCompleted];
            error = commands.error;
        }
        NSData *said = pipeline && !error ? nil : [[error localizedDescription] ?: @"no pipeline" dataUsingEncoding:NSUTF8StringEncoding];
        uint32_t size = (uint32_t)said.length;
        fwrite(&size, 4, 1, stdout);
        if (size) fwrite(said.bytes, 1, size, stdout);
        else for (int i = 0; i < 3; i++) fwrite(buffers[i].contents, 1, head[5 + i], stdout);
        fflush(stdout);
        alarm(0);
    }
}
