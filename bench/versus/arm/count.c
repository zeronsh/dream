#include <inttypes.h>
#include <qemu-plugin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

QEMU_PLUGIN_EXPORT int qemu_plugin_version = QEMU_PLUGIN_VERSION;

enum { LOADS, STORES, BRANCHES, VECTOR, FLOATS, REST, KINDS };
static const char *const names[KINDS] = { "loads", "stores", "branches", "vector", "floats", "rest" };

typedef struct {
    uint64_t of[KINDS];
} Counts;

typedef struct Block {
    uint64_t at, length, runs;
    struct Block *next;
} Block;

static struct qemu_plugin_scoreboard *board;
static Block *blocks;
static const char *hot;

static int kind(uint32_t i) {
    uint32_t group = i >> 25 & 15;
    if ((group & 5) == 4) {
        uint32_t form = i >> 28 & 3, vector = i >> 26 & 1, size = i >> 30, opc = i >> 22 & 3;
        if (form == 1 && !(i >> 24 & 1)) return LOADS;
        if (form != 3) return opc & 1 ? LOADS : STORES;
        if (vector && size == 0 && opc == 2) return STORES;
        return opc ? LOADS : STORES;
    }
    if ((group & 14) == 10) return (i >> 25 & 127) == 0x6a ? REST : BRANCHES;
    if ((group & 7) == 7) return i >> 28 & 1 && !(i >> 30 & 1) ? FLOATS : VECTOR;
    return REST;
}

static void ran(unsigned int cpu, void *block) {
    ((Block *)block)->runs++;
}

static Block *block_at(uint64_t at, uint64_t length) {
    for (Block *b = blocks; b; b = b->next)
        if (b->at == at && b->length == length) return b;
    Block *b = calloc(1, sizeof *b);
    *b = (Block){ at, length, 0, blocks };
    return blocks = b;
}

static void translate(struct qemu_plugin_tb *tb, void *none) {
    size_t n = qemu_plugin_tb_n_insns(tb);
    for (size_t k = 0; k < n; k++) {
        uint32_t word = 0;
        qemu_plugin_insn_data(qemu_plugin_tb_get_insn(tb, k), &word, sizeof word);
        int of = kind(word);
        qemu_plugin_u64 entry = { board, offsetof(Counts, of) + of * sizeof(uint64_t) };
        qemu_plugin_register_vcpu_insn_exec_inline_per_vcpu(qemu_plugin_tb_get_insn(tb, k), QEMU_PLUGIN_INLINE_ADD_U64, entry, 1);
    }
    if (hot) qemu_plugin_register_vcpu_tb_exec_cb(tb, ran, QEMU_PLUGIN_CB_NO_REGS, block_at(qemu_plugin_tb_vaddr(tb), n));
}

static void finish(void *data) {
    FILE *out = fopen(data, "w");
    if (!out) return;
    for (int k = 0; k < KINDS; k++) {
        qemu_plugin_u64 entry = { board, offsetof(Counts, of) + k * sizeof(uint64_t) };
        fprintf(out, "%s %" PRIu64 "\n", names[k], qemu_plugin_u64_sum(entry));
    }
    fclose(out);
    if (!hot || !(out = fopen(hot, "w"))) return;
    for (Block *b = blocks; b; b = b->next)
        if (b->runs) fprintf(out, "%" PRIx64 " %" PRIu64 " %" PRIu64 "\n", b->at, b->length, b->runs);
    fclose(out);
}

QEMU_PLUGIN_EXPORT int qemu_plugin_install(qemu_plugin_id_t id, const qemu_info_t *info, int argc, char **argv) {
    char *out = NULL;
    for (int k = 0; k < argc; k++) {
        if (!strncmp(argv[k], "out=", 4)) out = strdup(argv[k] + 4);
        if (!strncmp(argv[k], "hot=", 4)) hot = strdup(argv[k] + 4);
    }
    if (!out) return -1;
    board = qemu_plugin_scoreboard_new(sizeof(Counts));
    qemu_plugin_register_vcpu_tb_trans_cb(id, translate, NULL);
    qemu_plugin_register_atexit_cb(id, finish, out);
    return 0;
}
