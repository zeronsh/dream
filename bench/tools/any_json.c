#include "yyjson.h"

static size_t count(yyjson_val *v) {
    size_t i, len, sum = 1;
    yyjson_val *key, *inner;
    if (yyjson_is_arr(v)) {
        yyjson_arr_foreach(v, i, len, inner) sum += count(inner);
    } else if (yyjson_is_obj(v)) {
        yyjson_obj_foreach(v, i, len, key, inner) sum += count(inner);
    }
    return sum;
}

int main(int argc, char **argv) {
    yyjson_read_err wrong;
    yyjson_doc *doc = yyjson_read_file(argv[1], 0, NULL, &wrong);
    if (!doc) return fprintf(stderr, "%s at %zu\n", wrong.msg, wrong.pos), 1;
    size_t written;
    char *text = yyjson_write(doc, 0, &written);
    FILE *f = fopen(argv[2], "wb");
    if (!f || fwrite(text, 1, written, f) != written || fclose(f)) return perror(argv[2]), 1;
    printf("%zu values, %zu bytes\n", count(yyjson_doc_get_root(doc)), written);
}
