#pragma once
#include <stdio.h>
#include <stdlib.h>

static char *load(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    *len = ftell(f);
    rewind(f);
    char *text = malloc(*len + 1);
    *len = fread(text, 1, *len, f);
    text[*len] = 0;
    fclose(f);
    return text;
}
