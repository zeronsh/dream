#include <stdint.h>
typedef int64_t (*Run)(void *state, int64_t given);
typedef struct Host {
    uint32_t version;
    void *user;
    int32_t (*add)(void *user, const char *name, Run run, void *state);
    int64_t (*ask)(void *user, int64_t number);
} Host;
