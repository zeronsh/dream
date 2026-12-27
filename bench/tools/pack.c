#include <stdio.h>
#include <string.h>
#include <zlib.h>

int main(int argc, char **argv) {
    static char block[1 << 16];
    unsigned long read = 0, written = 0;
    int n;
    if (!strcmp(argv[1], "unpack")) {
        gzFile from = gzopen(argv[2], "rb");
        FILE *to = fopen(argv[3], "wb");
        if (!from || !to) return perror("open"), 1;
        while ((n = gzread(from, block, sizeof block)) > 0) written += fwrite(block, 1, n, to);
        read = gzoffset(from);
        if (n < 0 || gzclose(from) != Z_OK || fclose(to)) return fprintf(stderr, "damaged\n"), 1;
    } else {
        FILE *from = fopen(argv[2], "rb");
        gzFile to = gzopen(argv[3], "wb");
        if (!from || !to) return perror("open"), 1;
        while ((n = fread(block, 1, sizeof block, from)) > 0) read += gzwrite(to, block, n);
        gzflush(to, Z_FINISH);
        written = gzoffset(to);
        if (gzclose(to) != Z_OK) return fprintf(stderr, "not written\n"), 1;
    }
    printf("%lu -> %lu\n", read, written);
}
