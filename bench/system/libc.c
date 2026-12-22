#include "common.h"

static int visit(const char *folder, uint64_t *sum) {
    DIR *d = opendir(folder);
    need(d != 0, folder);
    struct dirent *e;
    char path[4096];
    while ((e = readdir(d))) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        if (e->d_type == DT_DIR) {
            snprintf(path, sizeof path, "%s/%s", folder, e->d_name);
            visit(path, sum);
        } else {
            ++*sum;
        }
    }
    return closedir(d);
}

static char *load(const char *path, size_t *size) {
    FILE *f = fopen(path, "r");
    need(f != 0, path);
    fseek(f, 0, SEEK_END);
    *size = ftell(f);
    rewind(f);
    char *bytes = malloc(*size + 1);
    *size = fread(bytes, 1, *size, f);
    fclose(f);
    return bytes;
}

static void save(const char *path, const char *bytes, size_t size) {
    FILE *f = fopen(path, "w");
    need(f != 0, path);
    fwrite(bytes, 1, size, f);
    fclose(f);
}

static void copy(const char *from, const char *to) {
    static char block[65536];
    FILE *a = fopen(from, "r"), *b = fopen(to, "w");
    need(a && b, "copy");
    size_t n;
    while ((n = fread(block, 1, sizeof block, a))) fwrite(block, 1, n, b);
    fclose(a);
    fclose(b);
}

static uint64_t files(const char *what, size_t reps, const char *folder) {
    char small[4096], large[4096], made[4096], other[4096], path[4096];
    snprintf(small, sizeof small, "%s/small", folder);
    snprintf(large, sizeof large, "%s/large", folder);
    snprintf(made, sizeof made, "%s/made.libc", folder);
    snprintf(other, sizeof other, "%s/other.libc", folder);
    uint64_t sum = 0;
    struct stat about;
    size_t size;
    if (IS("open_close")) TIMES fclose(fopen(small, "r"));
    else if (IS("stat")) TIMES sum += stat(small, &about) + about.st_size;
    else if (IS("stat_missing")) TIMES sum += !access("/no/such/file", F_OK);
    else if (IS("stat_open")) {
        int fd = open(small, O_RDONLY);
        TIMES sum += fstat(fd, &about) + about.st_size;
    } else if (IS("read_at_64")) {
        FILE *f = fopen(large, "r");
        char bytes[64];
        TIMES fseek(f, i % 1000 * 64, SEEK_SET), sum += fread(bytes, 1, 64, f);
    } else if (IS("read_blocks")) TIMES {
        static char block[65536];
        FILE *f = fopen(large, "r");
        size_t n;
        while ((n = fread(block, 1, sizeof block, f))) sum += n;
        fclose(f);
    }
    else if (IS("load_small")) TIMES free(load(small, &size)), sum += size;
    else if (IS("load_large")) TIMES free(load(large, &size)), sum += size;
    else if (IS("cat")) TIMES {
        char *bytes = load(small, &size);
        fwrite(bytes, 1, size, stdout);
        fflush(stdout);
        free(bytes);
    }
    else if (IS("save_small")) TIMES save(made, "twenty bytes of text", 20);
    else if (IS("save_large")) {
        char *bytes = load(large, &size);
        TIMES save(made, bytes, size);
    } else if (IS("copy_small")) TIMES copy(small, made);
    else if (IS("copy_large")) TIMES copy(large, made);
    else if (IS("map_large")) TIMES {
        int fd = open(large, O_RDONLY);
        fstat(fd, &about);
        unsigned char *p = mmap(0, about.st_size, PROT_READ, MAP_PRIVATE, fd, 0);
        close(fd);
        for (size_t k = 0; k < about.st_size; k += 4096) sum += p[k];
        munmap(p, about.st_size);
    }
    else if (IS("create_remove")) TIMES fclose(fopen(made, "w")), unlink(made);
    else if (IS("rename")) {
        save(made, "x", 1);
        TIMES rename(made, other), rename(other, made);
    } else if (IS("folder")) {
        snprintf(path, sizeof path, "%s/folder.libc", folder);
        TIMES mkdir(path, 0777), rmdir(path);
    } else if (IS("list")) {
        snprintf(path, sizeof path, "%s/many", folder);
        TIMES {
            struct dirent **all;
            int n = scandir(path, &all, 0, alphasort);
            sum += n - 2;
            while (n--) free(all[n]);
            free(all);
        }
    } else if (IS("walk")) {
        snprintf(path, sizeof path, "%s/tree", folder);
        TIMES visit(path, &sum);
    } else if (IS("read_lines")) {
        snprintf(path, sizeof path, "%s/lines", folder);
        TIMES {
            FILE *f = fopen(path, "r");
            char *line = 0;
            size_t room = 0;
            ssize_t n;
            while ((n = getline(&line, &room, f)) > 0) sum += n - 1;
            free(line);
            fclose(f);
        }
    } else if (IS("write_lines")) TIMES {
        FILE *f = fopen(made, "w");
        for (int k = 0; k < 100000; k++) fputs(LINE, f);
        fclose(f);
    }
    else need(0, what);
    return sum;
}

int main(int count, char **args) {
    const char *what = args[1];
    size_t reps = strtoul(args[2], 0, 10);
    uint64_t sum = 0;
    struct timespec t;
    if (IS("none")) return 0;
    else if (IS("now")) TIMES clock_gettime(CLOCK_MONOTONIC, &t), sum += t.tv_nsec;
    else if (IS("time")) TIMES clock_gettime(CLOCK_REALTIME, &t), sum += t.tv_nsec;
    else if (IS("recent")) TIMES clock_gettime(CLOCK_MONOTONIC_COARSE, &t), sum += t.tv_nsec;
    else if (IS("random_16")) {
        unsigned char bytes[16];
        TIMES sum += getentropy(bytes, 16) + bytes[0];
    } else if (IS("rand")) TIMES sum += random();
    else if (IS("env")) TIMES sum += strlen(getenv("PATH"));
    else if (IS("print_lines")) TIMES fputs(LINE, stdout);
    else if (IS("error_lines")) TIMES fputs(LINE, stderr);
    else if (strstr("run_true start_true capture_echo", what)) sum = children(what, reps);
    else if (IS("parallel")) sum = parallel(reps);
    else if (IS("memory_1m") || IS("memory_64m")) TIMES {
        size_t size = IS("memory_1m") ? 1 << 20 : 1 << 26;
        char *p = malloc(size);
        memset(p, i, size);
        sum += ((volatile char *)p)[size / 2];
        free(p);
    }
    else if (strstr("tcp_accept tcp_echo tcp_bulk udp_echo", what)) sum = network(what, reps);
    else sum = files(what, reps, args[3]);
    if (sum == 1) fputs("one\n", stderr);
}
