#define _GNU_SOURCE
#include <dirent.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { FOLDERS = 80, FILES = 100, SIZE = 2000, LARGE = 256 << 20 };

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e3 + t.tv_nsec / 1e6;
}

static void told(const char *name, double from) { printf("%s %f ms\n", name, now() - from); }

static uint64_t walk(int parent, const char *name) {
    int fd = openat(parent, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    DIR *dir = fdopendir(fd);
    uint64_t total = 0;
    for (struct dirent *e; (e = readdir(dir));) {
        if (e->d_name[0] == '.' && (!e->d_name[1] || (e->d_name[1] == '.' && !e->d_name[2]))) continue;
        if (e->d_type == DT_DIR) { total += walk(fd, e->d_name); continue; }
        struct stat s;
        fstatat(fd, e->d_name, &s, 0);
        total += s.st_size;
    }
    closedir(dir);
    return total;
}

static void clear(int parent, const char *name) {
    int fd = openat(parent, name, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd < 0) return;
    DIR *dir = fdopendir(fd);
    for (struct dirent *e; (e = readdir(dir));) {
        if (e->d_name[0] == '.' && (!e->d_name[1] || (e->d_name[1] == '.' && !e->d_name[2]))) continue;
        if (e->d_type == DT_DIR) clear(fd, e->d_name);
        else unlinkat(fd, e->d_name, 0);
    }
    closedir(dir);
    unlinkat(parent, name, AT_REMOVEDIR);
}

int main(int argc, char **argv) {
    static unsigned char block[65536], text[65536];
    char at[4096], path[4200], copy[4200];
    snprintf(at, sizeof at, "%s/%s", argv[2], strrchr(argv[0], '/') + 1);
    clear(AT_FDCWD, at);
    mkdir(at, 0777);
    for (int i = 0; i < 65536; i++) block[i] = i % 251;
    uint64_t sum = 0;
    double from = now();
    for (int d = 0; d < FOLDERS; d++) {
        snprintf(path, sizeof path, "%s/d%d", at, d);
        mkdir(path, 0777);
        for (int f = 0; f < FILES; f++) {
            snprintf(path, sizeof path, "%s/d%d/f%d", at, d, f);
            int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
            if (write(fd, block, SIZE) != SIZE) return 1;
            close(fd);
        }
    }
    told("write_small", from);
    from = now();
    for (int i = 0; i < 5; i++) sum += walk(AT_FDCWD, at);
    told("walk", from);
    from = now();
    for (int i = 0; i < 5; i++)
        for (int d = 0; d < FOLDERS; d++)
            for (int f = 0; f < FILES; f++) {
                snprintf(path, sizeof path, "%s/d%d/f%d", at, d, f);
                int fd = open(path, O_RDONLY | O_CLOEXEC);
                ssize_t n = read(fd, text, sizeof text);
                close(fd);
                sum += n + text[f];
            }
    told("read_small", from);
    from = now();
    clear(AT_FDCWD, at);
    told("remove_small", from);
    mkdir(at, 0777);
    snprintf(path, sizeof path, "%s/large", at);
    from = now();
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    for (int i = 0; i < LARGE / 65536; i++) if (write(fd, block, 65536) != 65536) return 1;
    close(fd);
    told("write_large", from);
    from = now();
    fd = open(path, O_RDONLY | O_CLOEXEC);
    for (ssize_t n; (n = read(fd, text, sizeof text)) > 0;) sum += n + text[0];
    close(fd);
    told("read_large", from);
    from = now();
    snprintf(copy, sizeof copy, "%s/copy", at);
    fd = open(path, O_RDONLY | O_CLOEXEC);
    int to = open(copy, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0666);
    while (copy_file_range(fd, 0, to, 0, 1 << 30, 0) > 0) {}
    close(fd);
    close(to);
    told("copy_large", from);
    struct stat s;
    stat(copy, &s);
    sum += s.st_size;
    snprintf(path, sizeof path, "%s/lines", at);
    from = now();
    FILE *out = fopen(path, "w");
    setvbuf(out, 0, _IOFBF, 65536);
    for (uint32_t i = 0; i < 3000000; i++) {
        char line[16] = "line ", *end = line + sizeof line, *p = end;
        *--p = '\n';
        uint32_t v = i;
        do *--p = '0' + v % 10; while (v /= 10);
        *--p = ' ';
        p -= 4;
        memcpy(p, "line", 4);
        fwrite_unlocked(p, 1, end - p, out);
    }
    fclose(out);
    told("write_lines", from);
    stat(path, &s);
    sum += s.st_size;
    clear(AT_FDCWD, at);
    fprintf(stderr, "%lu\n", sum);
    return 0;
}
