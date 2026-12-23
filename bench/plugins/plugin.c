#include "plugin.h"
static const Host *host;
static int64_t total;
static int64_t scale(void *state, int64_t given) { return given * *(int64_t *)state + total; }
static int64_t count(void *state, int64_t given) { return total += given & 3; }
static int64_t asks(void *state, int64_t given) { return host->ask(host->user, given) + 1; }
int32_t plugin_start(const Host *h) {
    static int64_t factor = 7;
    if (h->version != 3) return -1;
    host = h;
    total = 0;
    if (h->add(h->user, "scale", scale, &factor)) return -2;
    if (h->add(h->user, "count", count, 0)) return -2;
    return h->add(h->user, "ask", asks, 0) ? -2 : 0;
}
int64_t plugin_stop(void) { return total; }
