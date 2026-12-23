#include "plugin.h"
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define PLUGINS 8
typedef struct { const char *name; Run run; void *state; } Command;
typedef struct { Command commands[64]; int count; int64_t asked; } Registry;

static int32_t add(void *user, const char *name, Run run, void *state) {
    Registry *r = user;
    if (r->count == 64) return -1;
    r->commands[r->count++] = (Command){name, run, state};
    return 0;
}
static int64_t ask(void *user, int64_t number) { return ((Registry *)user)->asked += number & 1; }
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e3 + t.tv_nsec / 1e6; }

int main(int argc, char **argv) {
    int rounds = atoi(argv[2]);
    int64_t calls = atoll(argv[3]), sum = 0;
    Registry r = {0};
    Host host = {3, &r, add, ask};
    double loading = 0, calling = 0;
    for (int round = 0; round < rounds; round++) {
        void *all[PLUGINS];
        double t = now();
        r.count = 0;
        for (int i = 0; i < PLUGINS; i++) {
            char file[64];
            snprintf(file, sizeof file, "./%s%d.so", argv[1], i);
            all[i] = dlopen(file, RTLD_NOW | RTLD_LOCAL);
            if (!all[i]) { puts(dlerror()); return 1; }
            int32_t (*start)(const Host *) = dlsym(all[i], "plugin_start");
            if (!start || start(&host)) return 1;
        }
        double u = now();
        for (int64_t i = 0; i < calls; i++) {
            Command *c = &r.commands[i % r.count];
            sum = sum * 31 + c->run(c->state, i);
        }
        double v = now();
        for (int i = 0; i < r.count; i++) sum += strlen(r.commands[i].name);
        for (int i = PLUGINS; i--;) {
            int64_t (*stop)(void) = dlsym(all[i], "plugin_stop");
            sum += stop();
            dlclose(all[i]);
        }
        loading += u - t + now() - v;
        calling += v - u;
    }
    printf("%ld %ld\n", (long)sum, (long)r.asked);
    fprintf(stderr, "%.3f %.3f\n", loading, calling);
    return 0;
}
