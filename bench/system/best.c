#include "common.h"

struct entry {
    uint64_t inode;
    int64_t next;
    uint16_t size;
    uint8_t kind;
#ifdef __FreeBSD__
    uint8_t room;
    uint16_t length, more_room;
#endif
    char name[];
};

static ssize_t entries(int fd, char *block, size_t size) {
#ifdef __FreeBSD__
    return getdirentries(fd, block, size, 0);
#else
    return syscall(SYS_getdents64, fd, block, size);
#endif
}

static size_t size_at(const char *path) {
#ifdef __FreeBSD__
    struct stat about;
    return fstatat(AT_FDCWD, path, &about, 0) ? 0 : about.st_size;
#else
    struct statx about;
    return statx(AT_FDCWD, path, AT_STATX_SYNC_AS_STAT, STATX_SIZE, &about) ? 0 : about.stx_size;
#endif
}

struct text {
    const char *at;
    size_t len;
};

static struct {
    char *at, *end;
} arena;

static char *take(size_t size) {
    if (size > (size_t)(arena.end - arena.at)) {
        size_t step = size > 1 << 20 ? size : 1 << 20;
        arena.at = mmap(0, step, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        arena.end = arena.at + step;
    }
    char *p = arena.at;
    arena.at += (size + 7) & ~7ul;
    return p;
}

static int visit(int parent, const char *name, uint64_t *sum) {
    char block[32768];
    int fd = openat(parent, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    need(fd >= 0, name);
    ssize_t n;
    while ((n = entries(fd, block, sizeof block)) > 0) {
        for (char *at = block; at < block + n; at += ((struct entry *)at)->size) {
            struct entry *e = (void *)at;
            if (e->name[0] == '.' && (!e->name[1] || (e->name[1] == '.' && !e->name[2]))) continue;
            if (e->kind == DT_DIR) visit(fd, e->name, sum);
            else ++*sum;
        }
    }
    return close(fd);
}

static int by_name(const void *a, const void *b) {
    const struct text *x = a, *y = b;
    int c = memcmp(x->at, y->at, x->len < y->len ? x->len : y->len);
    return c ? c : (x->len > y->len) - (x->len < y->len);
}

static size_t list(const char *path) {
    static struct text all[4096];
    static char names[1 << 18];
    char block[32768], *to = names;
    size_t count = 0;
    int fd = open(path, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    ssize_t n;
    while ((n = entries(fd, block, sizeof block)) > 0) {
        for (char *at = block; at < block + n; at += ((struct entry *)at)->size) {
            struct entry *e = (void *)at;
            size_t len = strlen(e->name);
            if (e->name[0] == '.' && (len == 1 || (len == 2 && e->name[1] == '.'))) continue;
            memcpy(to, e->name, len);
            all[count++] = (struct text){to, len};
            to += len;
        }
    }
    close(fd);
    qsort(all, count, sizeof *all, by_name);
    return count;
}

static size_t size_of(int fd) {
    struct stat about;
    need(!fstat(fd, &about), "fstat");
    return about.st_size;
}

static size_t load(const char *path, char **bytes) {
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    size_t size = size_of(fd), have = 0;
    if (size >= 1 << 20) {
        *bytes = mmap(0, size + 1, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        madvise(*bytes, size + 1, MADV_HUGEPAGE);
    } else {
        *bytes = take(size + 1);
    }
    while (have < size) {
        ssize_t n = read(fd, *bytes + have, size + 1 - have);
        if (n <= 0) break;
        have += n;
    }
    close(fd);
    return have;
}

static void drop(char *bytes, size_t size) {
    if (size >= 1 << 20) munmap(bytes, size + 1);
    else arena.at = bytes;
}

static void write_all(int fd, const char *at, size_t size) {
    while (size) {
        ssize_t n = write(fd, at, size);
        need(n > 0, "write");
        at += n, size -= n;
    }
}

static void save(const char *path, const char *bytes, size_t size) {
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    write_all(fd, bytes, size);
    close(fd);
}

static ssize_t write_synced(int fd, const struct iovec *parts, int count, off_t at) {
#ifdef __FreeBSD__
    ssize_t n = pwritev(fd, parts, count, at);
    return fdatasync(fd) ? -1 : n;
#else
    return pwritev2(fd, parts, count, at, RWF_DSYNC);
#endif
}

static void copy(const char *from, const char *to) {
    int a = open(from, O_RDONLY | O_CLOEXEC), b = open(to, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    ssize_t n;
    while ((n = copy_file_range(a, 0, b, 0, 1 << 30, 0)) > 0) {}
    need(!n, "copy_file_range");
    close(a);
    close(b);
}

static uint64_t read_lines(const char *path) {
    static char block[65536 + 4096];
    uint64_t sum = 0;
    size_t have = 0;
    ssize_t n;
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    while ((n = read(fd, block + have, 65536)) > 0) {
        char *at = block, *end = block + have + n, *stop;
        while ((stop = memchr(at, '\n', end - at))) sum += stop - at, at = stop + 1;
        have = end - at;
        memmove(block, at, have);
    }
    close(fd);
    return sum + have;
}

static uint64_t files(const char *what, size_t reps, const char *folder) {
    char small[4096], large[4096], made[4096], other[4096], path[4096];
    snprintf(small, sizeof small, "%s/small", folder);
    snprintf(large, sizeof large, "%s/large", folder);
    snprintf(made, sizeof made, "%s/made.best", folder);
    snprintf(other, sizeof other, "%s/other.best", folder);
    uint64_t sum = 0;
    char *bytes;
    if (IS("open_close")) TIMES close(open(small, O_RDONLY | O_CLOEXEC));
    else if (IS("stat")) TIMES sum += size_at(small);
    else if (IS("stat_missing")) TIMES sum += !access("/no/such/file", F_OK);
    else if (IS("stat_open")) {
        int fd = open(small, O_RDONLY);
        TIMES sum += size_of(fd);
    } else if (IS("read_at_64")) {
        int fd = open(large, O_RDONLY);
        char block[64];
        TIMES sum += pread(fd, block, 64, i % 1000 * 64);
    } else if (IS("read_blocks")) TIMES {
        static char block[65536];
        int fd = open(large, O_RDONLY | O_CLOEXEC);
        ssize_t n;
        while ((n = read(fd, block, sizeof block)) > 0) sum += n;
        close(fd);
    }
    else if (IS("load_small") || IS("load_large")) TIMES {
        size_t size = load(IS("load_small") ? small : large, &bytes);
        sum += size;
        drop(bytes, size);
    }
    else if (IS("cat")) TIMES {
        size_t size = load(small, &bytes);
        write_all(1, bytes, size);
        drop(bytes, size);
    }
    else if (IS("save_small")) TIMES save(made, "twenty bytes of text", 20);
    else if (IS("save_large")) {
        size_t size = load(large, &bytes);
        TIMES save(made, bytes, size);
    } else if (IS("append")) TIMES {
        int fd = open(made, O_WRONLY | O_CREAT | O_APPEND | O_CLOEXEC, 0666);
        write_all(fd, "twenty bytes of text", 20);
        close(fd);
    }
    else if (IS("write_synced")) {
        struct iovec parts[2] = {{"twenty bytes ", 13}, {"of text", 7}};
        int fd = open(made, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
        TIMES need(write_synced(fd, parts, 2, i * 20) == 20, what);
        close(fd);
    } else if (IS("copy_small")) TIMES copy(small, made);
    else if (IS("copy_large")) TIMES copy(large, made);
    else if (IS("map_large")) TIMES {
        int fd = open(large, O_RDONLY | O_CLOEXEC);
        size_t size = size_of(fd);
        unsigned char *p = mmap(0, size, PROT_READ, MAP_PRIVATE | MAP_POPULATE, fd, 0);
        close(fd);
        for (size_t k = 0; k < size; k += 4096) sum += p[k];
        munmap(p, size);
    }
    else if (IS("create_remove")) TIMES close(open(made, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666)), unlink(made);
    else if (IS("rename")) {
        save(made, "x", 1);
        TIMES rename(made, other), rename(other, made);
    } else if (IS("folder")) {
        snprintf(path, sizeof path, "%s/folder.best", folder);
        TIMES mkdir(path, 0777), rmdir(path);
    } else if (IS("list")) {
        snprintf(path, sizeof path, "%s/many", folder);
        TIMES sum += list(path);
    } else if (IS("walk")) {
        snprintf(path, sizeof path, "%s/tree", folder);
        TIMES visit(AT_FDCWD, path, &sum);
    } else if (IS("read_line")) TIMES sum += read_lines(small);
    else if (IS("read_lines")) {
        snprintf(path, sizeof path, "%s/lines", folder);
        TIMES sum += read_lines(path);
    } else if (IS("write_lines")) TIMES {
        static char block[65536];
        size_t used = 0, size = sizeof LINE - 1;
        int fd = open(made, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
        for (int k = 0; k < 100000; k++) {
            if (used + size > sizeof block) write_all(fd, block, used), used = 0;
            memcpy(block + used, LINE, size), used += size;
        }
        write_all(fd, block, used);
        close(fd);
    }
    else need(0, what);
    return sum;
}

static void print_lines(size_t reps) {
    static char block[65536];
    size_t used = 0, size = sizeof LINE - 1;
    TIMES {
        if (used + size > sizeof block) write_all(1, block, used), used = 0;
        memcpy(block + used, LINE, size), used += size;
    }
    write_all(1, block, used);
}

static uint64_t next(uint64_t *s) {
    uint64_t sum = s[0] + s[3], result = (sum << 23 | sum >> 41) + s[0], t = s[1] << 17;
    s[2] ^= s[0], s[3] ^= s[1], s[1] ^= s[2], s[0] ^= s[3], s[2] ^= t;
    s[3] = s[3] << 45 | s[3] >> 19;
    return result;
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
        TIMES sum += getrandom(bytes, 16, 0) + bytes[0];
    } else if (IS("rand")) {
        uint64_t s[4];
        sum += getrandom(s, 32, 0);
        TIMES sum += next(s);
    } else if (IS("env")) TIMES sum += strlen(getenv("PATH"));
    else if (IS("print_lines")) print_lines(reps);
    else if (IS("error_lines")) TIMES write_all(2, LINE, sizeof LINE - 1);
    else if (strstr("run_true start_true capture_echo", what)) sum = children(what, reps);
    else if (IS("parallel")) sum = parallel(reps);
    else if (IS("memory_1m") || IS("memory_64m")) {
        size_t size = IS("memory_1m") ? 1 << 20 : 1 << 26;
        char *p = mmap(0, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        madvise(p, size, MADV_HUGEPAGE);
        TIMES memset(p, i, size), sum += ((volatile char *)p)[size / 2];
    } else if (strstr("tcp_accept tcp_echo tcp_bulk udp_echo", what)) sum = network(what, reps);
    else sum = files(what, reps, args[3]);
    if (sum == 1) write_all(2, "one\n", 4);
}
