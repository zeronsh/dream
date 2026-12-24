#include "quill.h"
#include <node_api.h>
#include <stdlib.h>

#define MOST 8

typedef struct {
    napi_env env;
    napi_ref call;
} Back;

static double back(const double *given, size_t count, uint8_t *user) {
    Back *b = (Back *)user;
    napi_value f, none, all[MOST], answer;
    double x = 0;
    napi_get_reference_value(b->env, b->call, &f);
    napi_get_undefined(b->env, &none);
    for (size_t i = 0; i < count && i < MOST; i++) napi_create_double(b->env, given[i], &all[i]);
    if (napi_call_function(b->env, none, f, count, all, &answer) == napi_ok) napi_get_value_double(b->env, answer, &x);
    return x;
}

static void ended(napi_env env, void *q, void *hint) {
    (void)env, (void)hint;
    quill_free(q);
}

static napi_value made(napi_env env, napi_callback_info info) {
    (void)info;
    napi_value v;
    napi_create_external(env, quill_new(), ended, NULL, &v);
    return v;
}

static char *text(napi_env env, napi_value v, size_t *len) {
    napi_get_value_string_utf8(env, v, NULL, 0, len);
    char *t = malloc(*len + 1);
    napi_get_value_string_utf8(env, v, t, *len + 1, len);
    return t;
}

static int failed(napi_env env, Quill *q, int32_t code) {
    if (code == 0) return 0;
    size_t len = 0;
    const char *why = code > 0 ? quill_problem(q, &len) : "given up";
    napi_value message, error;
    napi_create_string_utf8(env, why, code > 0 ? len : NAPI_AUTO_LENGTH, &message);
    napi_create_error(env, NULL, message, &error);
    napi_throw(env, error);
    return 1;
}

static napi_value show(napi_env env, napi_callback_info info) {
    size_t count = 2, len;
    napi_value given[2], answer = NULL;
    Quill *q;
    napi_get_cb_info(env, info, &count, given, NULL, NULL);
    napi_get_value_external(env, given[0], (void **)&q);
    char *source = text(env, given[1], &len);
    const char *shown;
    if (!failed(env, q, quill_show(q, source, len, &shown, &len))) napi_create_string_utf8(env, shown, len, &answer);
    free(source);
    return answer;
}

static napi_value call(napi_env env, napi_callback_info info) {
    size_t count = 2 + MOST;
    napi_value given[2 + MOST], answer = NULL;
    Quill *q;
    char name[64];
    size_t len;
    double numbers[MOST], result;
    napi_get_cb_info(env, info, &count, given, NULL, NULL);
    napi_get_value_external(env, given[0], (void **)&q);
    napi_get_value_string_utf8(env, given[1], name, sizeof name, &len);
    for (size_t i = 2; i < count; i++) napi_get_value_double(env, given[i], &numbers[i - 2]);
    if (!failed(env, q, quill_call(q, name, len, numbers, count - 2, &result))) napi_create_double(env, result, &answer);
    return answer;
}

static napi_value define(napi_env env, napi_callback_info info) {
    size_t count = 4, len;
    napi_value given[4];
    Quill *q;
    uint32_t takes;
    napi_get_cb_info(env, info, &count, given, NULL, NULL);
    napi_get_value_external(env, given[0], (void **)&q);
    char *name = text(env, given[1], &len);
    napi_get_value_uint32(env, given[2], &takes);
    Back *b = malloc(sizeof *b);
    b->env = env;
    napi_create_reference(env, given[3], 1, &b->call);
    quill_define(q, name, len, takes, (HostCall){back, (uint8_t *)b});
    free(name);
    return NULL;
}

NAPI_MODULE_INIT() {
    napi_property_descriptor all[] = {
        {"made", NULL, made, NULL, NULL, NULL, napi_enumerable, NULL},
        {"show", NULL, show, NULL, NULL, NULL, napi_enumerable, NULL},
        {"call", NULL, call, NULL, NULL, NULL, napi_enumerable, NULL},
        {"define", NULL, define, NULL, NULL, NULL, napi_enumerable, NULL},
    };
    napi_define_properties(env, exports, 4, all);
    return exports;
}
