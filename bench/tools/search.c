#define _GNU_SOURCE
#include "files.h"
#include <ftw.h>
#include <pthread.h>
#include <stdatomic.h>
#include <string.h>
#include <unistd.h>

static char **paths, **found;
static size_t len, room;
static const char *wanted;
static atomic_size_t next;

static int note(const char *path, const struct stat *s, int kind, struct FTW *at) {
    if (kind != FTW_F) return 0;
    if (len == room) paths = realloc(paths, (room = room ? room * 2 : 1024) * sizeof *paths);
    paths[len++] = strdup(path);
    return 0;
}

static int by_name(const void *a, const void *b) { return strcmp(*(char **)a, *(char **)b); }

static char *search(const char *path) {
    size_t size, n = 1, written, width = strlen(wanted);
    char *text = load(path, &size), *out = NULL;
    if (!text) return NULL;
    char *hit = memmem(text, size, wanted, width);
    if (hit) {
        FILE *f = open_memstream(&out, &written);
        for (char *line = text, *end = text + size; hit;) {
            for (char *stop; (stop = memchr(line, '\n', hit - line)); line = stop + 1) n++;
            char *stop = memchr(hit, '\n', end - hit);
            if (!stop) stop = end;
            fprintf(f, "%s:%zu:%.*s\n", path, n, (int)(stop - line), line);
            hit = memmem(stop, end - stop, wanted, width);
            line = stop;
        }
        fclose(f);
    }
    free(text);
    return out;
}

static void *work(void *none) {
    for (size_t i; (i = atomic_fetch_add(&next, 1)) < len;) found[i] = search(paths[i]);
    return none;
}

int main(int argc, char **argv) {
    wanted = argv[1];
    if (nftw(argv[2], note, 64, FTW_PHYS)) return perror(argv[2]), 1;
    qsort(paths, len, sizeof *paths, by_name);
    found = calloc(len, sizeof *found);
    int count = sysconf(_SC_NPROCESSORS_ONLN);
    pthread_t threads[count];
    for (int i = 0; i < count; i++) pthread_create(&threads[i], NULL, work, NULL);
    for (int i = 0; i < count; i++) pthread_join(threads[i], NULL);
    for (size_t i = 0; i < len; i++)
        if (found[i]) fputs(found[i], stdout);
}
