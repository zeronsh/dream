#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdint.h>
#include <string.h>
#include "../beside.h"

typedef void (*any)(void);
typedef any (*finder)(void *, const char *);
typedef int32_t (*maker)(void *, uint64_t, uint32_t, const void *, const void *, uint64_t *);

static finder of_instance, of_device;
static maker drawings, kernels;

static int32_t makes(maker how, const char *what, void *device, uint64_t cache, uint32_t count, const void *plans, const void *heap, uint64_t *made) {
  if (is_refused(what)) return number("REFUSED_WITH");
  return how(device, cache, count, plans, heap, made);
}

static int32_t makes_drawings(void *d, uint64_t c, uint32_t n, const void *p, const void *h, uint64_t *m) { return makes(drawings, "a drawing", d, c, n, p, h, m); }
static int32_t makes_kernels(void *d, uint64_t c, uint32_t n, const void *p, const void *h, uint64_t *m) { return makes(kernels, "a kernel", d, c, n, p, h, m); }

static any device_finds(void *, const char *);

static any seen(const char *name, any found) {
  if (!found) return found;
  if (!strcmp(name, "vkCreateGraphicsPipelines")) return drawings = (maker)found, (any)makes_drawings;
  if (!strcmp(name, "vkCreateComputePipelines")) return kernels = (maker)found, (any)makes_kernels;
  if (!strcmp(name, "vkGetDeviceProcAddr")) return of_device = (finder)found, (any)device_finds;
  return found;
}

static any device_finds(void *device, const char *name) { return seen(name, of_device(device, name)); }

any vkGetInstanceProcAddr(void *instance, const char *name) {
  if (!of_instance) {
    const char *places[] = {getenv("REAL_VULKAN"), "/usr/lib/x86_64-linux-gnu/libvulkan.so.1", "/usr/lib/aarch64-linux-gnu/libvulkan.so.1", "/usr/lib64/libvulkan.so.1", "/usr/lib/libvulkan.so.1"};
    void *real = 0;
    for (int i = 0; i < 5 && !real; i++) real = places[i] ? dlopen(places[i], RTLD_NOW) : 0;
    if (!real) return 0;
    of_instance = (finder)dlsym(real, "vkGetInstanceProcAddr");
  }
  if (!strcmp(name, "vkGetInstanceProcAddr")) return (any)vkGetInstanceProcAddr;
  return seen(name, of_instance(instance, name));
}
