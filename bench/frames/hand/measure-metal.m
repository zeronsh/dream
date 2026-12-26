#import <Foundation/Foundation.h>
#import <Metal/Metal.h>
#include <mach/mach.h>
#include <objc/runtime.h>
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>

enum { MOST = 1 << 16 };
typedef struct { double from, to; } Span;

static struct {
    pthread_mutex_t lock;
    Span spans[MOST];
    double committed[MOST], work[MOST], process[MOST], waited[MOST];
    unsigned commits, encoders[3];
    double waiting;
    size_t near;
    id<MTLDevice> device;
    void (*commit)(id, SEL), (*wait)(id, SEL);
    id (*render)(id, SEL, id), (*compute)(id, SEL), (*copy)(id, SEL);
} m = { PTHREAD_MUTEX_INITIALIZER };

static double seconds(clockid_t clock) { return (double)clock_gettime_nsec_np(clock) / 1e9; }

static double process_time(void) {
    struct rusage u;
    getrusage(RUSAGE_SELF, &u);
    return (double)u.ru_utime.tv_sec + (double)u.ru_stime.tv_sec + (double)(u.ru_utime.tv_usec + u.ru_stime.tv_usec) / 1e6;
}

static void commit(id list, SEL own) {
    unsigned at = m.commits++;
    if (at < MOST) {
        [list addCompletedHandler:^(id<MTLCommandBuffer> done) {
            pthread_mutex_lock(&m.lock);
            m.spans[at] = (Span){ done.GPUStartTime, done.GPUEndTime };
            pthread_mutex_unlock(&m.lock);
        }];
        m.committed[at] = seconds(CLOCK_UPTIME_RAW), m.work[at] = seconds(CLOCK_THREAD_CPUTIME_ID), m.process[at] = process_time(), m.waited[at] = m.waiting;
        if (at % 64 == 0 && m.device.currentAllocatedSize > m.near) m.near = m.device.currentAllocatedSize;
    }
    m.commit(list, own);
}

static void waits(id list, SEL own) {
    double from = seconds(CLOCK_UPTIME_RAW);
    m.wait(list, own);
    m.waiting += seconds(CLOCK_UPTIME_RAW) - from;
}

enum { ROOMS = 31, PICTURES = 32, MOST_PARTS = 64, SAMPLES = 2048 };

static struct {
    id<MTLCounterSampleBuffer> times;
    id<MTLCommandBuffer> list;
    id<MTLComputeCommandEncoder> now;
    id<MTLComputePipelineState> state;
    id<MTLBuffer> rooms[ROOMS];
    NSUInteger from[ROOMS], shared[ROOMS];
    NSData *bytes[ROOMS];
    id<MTLTexture> pictures[PICTURES];
    unsigned part, at, start, parts[SAMPLES / 2];
    bool on;
    void (*set_state)(id, SEL, id), (*set_buffer)(id, SEL, id, NSUInteger, NSUInteger), (*set_bytes)(id, SEL, const void *, NSUInteger, NSUInteger), (*set_picture)(id, SEL, id, NSUInteger), (*set_shared)(id, SEL, NSUInteger, NSUInteger), (*threads)(id, SEL, MTLSize, MTLSize), (*groups)(id, SEL, MTLSize, MTLSize), (*end)(id, SEL);
} p;

static void next_part(void) {
    MTLComputePassDescriptor *plan = [MTLComputePassDescriptor computePassDescriptor];
    if (p.at + 2 <= SAMPLES && p.part < MOST_PARTS) {
        plan.sampleBufferAttachments[0].sampleBuffer = p.times;
        plan.sampleBufferAttachments[0].startOfEncoderSampleIndex = p.at;
        plan.sampleBufferAttachments[0].endOfEncoderSampleIndex = p.at + 1;
        p.parts[p.at / 2] = p.part++, p.at += 2;
    }
    p.now = [p.list computeCommandEncoderWithDescriptor:plan];
    if (p.state) p.set_state(p.now, @selector(setComputePipelineState:), p.state);
    for (NSUInteger i = 0; i < ROOMS; i++) {
        if (p.rooms[i]) p.set_buffer(p.now, @selector(setBuffer:offset:atIndex:), p.rooms[i], p.from[i], i);
        if (p.bytes[i]) p.set_bytes(p.now, @selector(setBytes:length:atIndex:), p.bytes[i].bytes, p.bytes[i].length, i);
        if (p.shared[i]) p.set_shared(p.now, @selector(setThreadgroupMemoryLength:atIndex:), p.shared[i], i);
        if (p.pictures[i]) p.set_picture(p.now, @selector(setTexture:atIndex:), p.pictures[i], i);
    }
}

static id begin_parts(id list) {
    p.list = list, p.state = nil, p.on = true;
    for (int i = 0; i < ROOMS; i++) p.rooms[i] = nil, p.bytes[i] = nil, p.shared[i] = 0, p.pictures[i] = nil;
    next_part();
    return p.now;
}

static void set_state(id e, SEL own, id state) { if (p.on) p.state = state, e = p.now; p.set_state(e, own, state); }
static void set_buffer(id e, SEL own, id room, NSUInteger from, NSUInteger at) { if (p.on) p.rooms[at] = room, p.from[at] = from, p.bytes[at] = nil, e = p.now; p.set_buffer(e, own, room, from, at); }
static void set_bytes(id e, SEL own, const void *bytes, NSUInteger count, NSUInteger at) { if (p.on) p.bytes[at] = [NSData dataWithBytes:bytes length:count], p.rooms[at] = nil, e = p.now; p.set_bytes(e, own, bytes, count, at); }
static void set_picture(id e, SEL own, id picture, NSUInteger at) { if (p.on) p.pictures[at] = picture, e = p.now; p.set_picture(e, own, picture, at); }
static void set_shared(id e, SEL own, NSUInteger count, NSUInteger at) { if (p.on) p.shared[at] = count, e = p.now; p.set_shared(e, own, count, at); }
static void threads(id e, SEL own, MTLSize all, MTLSize each) {
    if (!p.on) { p.threads(e, own, all, each); return; }
    p.threads(p.now, own, all, each), p.end(p.now, @selector(endEncoding)), next_part();
}
static void groups(id e, SEL own, MTLSize all, MTLSize each) {
    if (!p.on) { p.groups(e, own, all, each); return; }
    p.groups(p.now, own, all, each), p.end(p.now, @selector(endEncoding)), next_part();
}
static void end_parts(id e, SEL own) {
    if (!p.on) { p.end(e, own); return; }
    p.on = false, p.end(p.now, own), p.now = nil;
}

static void tell_parts(FILE *f) {
    NSData *data = [p.times resolveCounterRange:NSMakeRange(0, p.at)];
    const MTLCounterResultTimestamp *all = data.bytes;
    double sum[MOST_PARTS] = { 0 };
    unsigned count[MOST_PARTS] = { 0 };
    for (unsigned i = 0; i < p.at / 2; i++) {
        uint64_t from = all[i * 2].timestamp, to = all[i * 2 + 1].timestamp;
        if (from == MTLCounterErrorValue || to == MTLCounterErrorValue || to < from) continue;
        double took = (double)(to - from) / 1e3;
        unsigned part = p.parts[i];
        if (!count[part] || took < sum[part]) sum[part] = took;
        count[part]++;
    }
    for (unsigned i = 0; i < MOST_PARTS; i++) if (count[i]) fprintf(f, ",\"part_%02u\":%.2f", i, sum[i]);
}

static id render(id list, SEL own, id plan) { m.encoders[0]++; return m.render(list, own, plan); }
static id compute(id list, SEL own) {
    m.encoders[1]++;
    static unsigned last;
    if (p.times && m.commits >= 8) {
        if (last != m.commits) last = m.commits, p.part = 0;
        return begin_parts(list);
    }
    return m.compute(list, own);
}
static id copy(id list, SEL own) { m.encoders[2]++; return m.copy(list, own); }

static int earlier(const void *a, const void *b) {
    double x = ((const Span *)a)->from, y = ((const Span *)b)->from;
    return (x > y) - (x < y);
}

static void tell(void) {
    const char *file = getenv("MEASURE"), *frames_ = getenv("MEASURE_FRAMES");
    if (!file || !frames_) return;
    unsigned frames = (unsigned)atoi(frames_), all = m.commits < MOST ? m.commits : MOST;
    if (all < 10) return;
    usleep(20000);
    unsigned first = all / 5, last = all - 1;
    double per = (double)frames * (last - first) / all, busy = 0, end = 0, begun = 0;
    size_t count = 0;
    static Span kept[MOST];
    pthread_mutex_lock(&m.lock);
    for (unsigned i = first + 1; i <= last; i++) if (m.spans[i].to > 0) kept[count++] = m.spans[i];
    end = begun = m.spans[first].to;
    pthread_mutex_unlock(&m.lock);
    qsort(kept, count, sizeof(Span), earlier);
    for (size_t i = 0; i < count; i++) {
        double from = kept[i].from > end ? kept[i].from : end;
        if (kept[i].to > from) busy += kept[i].to - from, end = kept[i].to;
    }
    struct task_vm_info info;
    mach_msg_type_number_t size = TASK_VM_INFO_COUNT;
    task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&info, &size);
    FILE *f = fopen(file, "w");
    fprintf(f, "{\"card_us\":%.2f,\"frame_us\":%.2f,\"work_us\":%.2f,\"process_us\":%.2f,\"near_bytes\":%zu,\"footprint_bytes\":%llu,\"lists\":%.2f,\"passes\":%.2f,\"kernels\":%.2f,\"copies\":%.2f",
        busy / per * 1e6, (end - begun) / per * 1e6, (m.work[last] - m.work[first]) / per * 1e6, (m.process[last] - m.process[first]) / per * 1e6, m.near, info.phys_footprint, (double)all / frames, (double)m.encoders[0] / frames, (double)m.encoders[1] / frames, (double)m.encoders[2] / frames);
    if (p.times) tell_parts(f);
    fprintf(f, "}\n");
    fclose(f);
}

static void *swap_of(Class of, SEL name, void *with) { return (void *)method_setImplementation(class_getInstanceMethod(of, name), (IMP)with); }

__attribute__((constructor)) static void start(void) {
    if (!getenv("MEASURE")) return;
    @autoreleasepool {
        m.device = MTLCreateSystemDefaultDevice();
        id<MTLCommandBuffer> list = [[m.device newCommandQueue] commandBuffer];
        Class of = object_getClass(list);
        m.commit = swap_of(of, @selector(commit), commit), m.wait = swap_of(of, @selector(waitUntilCompleted), waits);
        m.render = swap_of(of, @selector(renderCommandEncoderWithDescriptor:), render), m.compute = swap_of(of, @selector(computeCommandEncoder), compute), m.copy = swap_of(of, @selector(blitCommandEncoder), copy);
        if (getenv("MEASURE_PARTS")) {
            MTLCounterSampleBufferDescriptor *plan = [MTLCounterSampleBufferDescriptor new];
            for (id<MTLCounterSet> set in m.device.counterSets) if ([set.name isEqualToString:MTLCommonCounterSetTimestamp]) plan.counterSet = set;
            plan.storageMode = MTLStorageModeShared, plan.sampleCount = SAMPLES;
            NSError *error = nil;
            p.times = [m.device newCounterSampleBufferWithDescriptor:plan error:&error];
            if (!p.times) { fprintf(stderr, "%s\n", error.description.UTF8String); return; }
            id<MTLComputeCommandEncoder> work = [[m.device newCommandQueue].commandBuffer computeCommandEncoder];
            Class own = object_getClass(work);
            [work endEncoding];
            p.set_state = swap_of(own, @selector(setComputePipelineState:), set_state), p.set_buffer = swap_of(own, @selector(setBuffer:offset:atIndex:), set_buffer), p.set_bytes = swap_of(own, @selector(setBytes:length:atIndex:), set_bytes);
            p.set_picture = swap_of(own, @selector(setTexture:atIndex:), set_picture), p.set_shared = swap_of(own, @selector(setThreadgroupMemoryLength:atIndex:), set_shared);
            p.threads = swap_of(own, @selector(dispatchThreads:threadsPerThreadgroup:), threads), p.groups = swap_of(own, @selector(dispatchThreadgroups:threadsPerThreadgroup:), groups), p.end = swap_of(own, @selector(endEncoding), end_parts);
        }
    }
    atexit(tell);
}
