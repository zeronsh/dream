#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <wchar.h>
#include <windows.h>
#include <winevt.h>
#else
#include <fcntl.h>
#include <signal.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#endif

#define COUNT(a) (sizeof(a) / sizeof(*(a)))
#define KEYS 96
#define TURNS 32

typedef struct { const char *name, *size, *file; int frames, is_swapped; } Set;
typedef struct { const char *name, *program, *functions, *tries; } Way;
typedef struct { char names[KEYS][32]; double all[KEYS][TURNS]; int turns[KEYS], count; } Table;

enum { WAYS = 12 };
static const Way sides[] = { { "dream", "dream" }, { "swap", "dream", "swap" }, { "c", "c" }, { "wgpu", "wgpu" } };
static const Way tries[4][WAYS] = {
    { { "dream", "dream" }, { "host", "dream", NULL, "host" }, { "index", "dream", NULL, "index" }, { "places", "dream", NULL, "places=5c109f" }, { "usage", "dream", NULL, "usage" }, { "uniform", "dream", "uniform", "uniform" }, { "all", "dream", "uniform", "host,index,usage,uniform,places=5c109f" }, { "swap", "dream", "swap" }, { "swap_uniform", "dream", "swap-uniform", "uniform" }, { "swap_all", "dream", "swap-uniform", "host,index,usage,uniform,places=5c109f" }, { "c", "c" } },
    { { "dream", "dream" }, { "host", "dream", NULL, "host" }, { "index", "dream", NULL, "index,indirect" }, { "places", "dream", NULL, "places=10008f" }, { "usage", "dream", NULL, "usage" }, { "all", "dream", NULL, "host,index,indirect,usage,places=10008f" }, { "swap", "dream", "swap" }, { "swap_all", "dream", "swap", "host,index,indirect,usage,places=10008f" }, { "c", "c" } },
    { { "dream", "dream" }, { "places", "dream", NULL, "places=1020300" }, { "usage", "dream", NULL, "usage" }, { "all", "dream", NULL, "usage,places=1020300" }, { "swap", "dream", "swap" }, { "swap_all", "dream", "swap", "usage,places=1020300" }, { "c", "c" } },
    { { "dream", "dream" }, { "near", "dream", NULL, "near" }, { "host", "dream", NULL, "host" }, { "index", "dream", NULL, "index,indirect" }, { "places", "dream", NULL, "places=300037" }, { "usage", "dream", NULL, "usage" }, { "all", "dream", NULL, "near,host,index,indirect,usage,places=300037" }, { "swap", "dream", "swap" }, { "swap_all", "dream", "swap", "near,host,index,indirect,usage,places=300037" }, { "c", "c" } },
};
static const Way *ways = sides;
static size_t way_count = COUNT(sides);
static Way named[WAYS];
static const Set sets[] = {
    { "scene", "100000 1920 1080", "", 2000, 0 },
    { "swarm", "1000000 1920 1080", "", 1000, 0 },
    { "filters", "1920 1080", "", 1200, 1 },
    { "damage", "40000 1920 1080", "40", 2000, 0 },
};
static const char *few[] = { "work_us", "submit_us", "wait_us", "process_us", "card_us", "frame_us", "near_bytes", "far_bytes", "allocations", "resident_bytes", "other_threads", "submits", "per_frame", "measured" };
static int needs_log = 1;

static void set(const char *name, const char *value) {
#ifdef _WIN32
    SetEnvironmentVariableA(name, value);
#else
    if (value) setenv(name, value, 1); else unsetenv(name);
#endif
}

static double now(void) {
#ifdef _WIN32
    LARGE_INTEGER n, f;
    QueryPerformanceCounter(&n);
    QueryPerformanceFrequency(&f);
    return (double)n.QuadPart * 1e3 / (double)f.QuadPart;
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
#endif
}

static int is_by_hand(const char *program) { return !strcmp(program, "c") || !strncmp(program, "c-", 2) || !strcmp(program, "wgpu"); }
static int is_changed(size_t w) { return ways[w].functions || ways[w].tries; }

static const char *program_of(const Set *s, size_t w) {
    static char program[64], from[64];
    snprintf(program, sizeof program, "%s-%s", s->name, ways[w].program);
    snprintf(from, sizeof from, "%s/%s", ways[w].functions ? ways[w].functions : "", s->name);
    set("MEASURE_SWAP", ways[w].functions ? from : NULL);
    set("MEASURE_TRY", ways[w].tries);
    set("VK_INSTANCE_LAYERS", is_changed(w) ? "VK_LAYER_DREAM_measure" : NULL);
    return program;
}

static int resets(double since) {
#ifdef _WIN32
    if (!needs_log) return 0;
    wchar_t query[300];
    swprintf(query, COUNT(query), L"*[System[Provider[@Name='nvlddmkm'] and (EventID=153 or EventID=14 or EventID=13) and TimeCreated[timediff(@SystemTime) <= %.0f]]]", since);
    EVT_HANDLE all = EvtQuery(NULL, L"System", query, EvtQueryChannelPath);
    if (!all) { printf("the log of the system cannot be read, so nothing is run\n"); exit(2); }
    int count = 0;
    EVT_HANDLE one[16];
    DWORD got = 0;
    while (EvtNext(all, 16, one, 2000, 0, &got)) for (DWORD i = 0; i < got; i++) EvtClose(one[i]), count++;
    if (GetLastError() != ERROR_NO_MORE_ITEMS) { printf("the log of the system cannot be read to its end, so nothing is run\n"); exit(2); }
    EvtClose(all);
    return count;
#else
    return since < 0;
#endif
}

static int run(const char *program, const char *rest, int limit, double *ms) {
    static double begun;
    double from = now();
    if (!begun) begun = from;
    int code = -1;
#ifdef _WIN32
    char line[600];
    snprintf(line, sizeof line, "%s.exe %s", program, rest);
    STARTUPINFOA start = { .cb = sizeof start, .dwFlags = STARTF_USESTDHANDLES };
    SECURITY_ATTRIBUTES kept = { sizeof kept, NULL, TRUE };
    HANDLE out = CreateFileA("out.txt", GENERIC_WRITE, FILE_SHARE_READ, &kept, CREATE_ALWAYS, 0, NULL);
    start.hStdOutput = start.hStdError = out;
    PROCESS_INFORMATION p;
    if (!CreateProcessA(NULL, line, NULL, NULL, TRUE, CREATE_NO_WINDOW | CREATE_SUSPENDED, NULL, NULL, &start, &p)) { printf("%s cannot be started: %lu\n", line, GetLastError()); exit(1); }
    DWORD_PTR own, whole;
    GetProcessAffinityMask(p.hProcess, &own, &whole);
    SetProcessAffinityMask(p.hProcess, own & 0xffff ? own & 0xffff & (own & 0xff00 ? 0x5555 : 0xff) : own);
    ResumeThread(p.hThread);
    if (WaitForSingleObject(p.hProcess, (DWORD)limit * 1000) == WAIT_TIMEOUT) { TerminateProcess(p.hProcess, 1); WaitForSingleObject(p.hProcess, 5000); printf("%s took longer than %d s and was stopped\n", line, limit); }
    DWORD got = 1;
    GetExitCodeProcess(p.hProcess, &got);
    code = (int)got;
    CloseHandle(p.hThread), CloseHandle(p.hProcess), CloseHandle(out);
#else
    char line[600];
    snprintf(line, sizeof line, "exec ./%s %s > out.txt 2>&1", program, rest);
    pid_t child = fork();
    if (!child) { alarm((unsigned)limit); execl("/bin/sh", "sh", "-c", line, (char *)NULL); _exit(127); }
    int status = 0;
    waitpid(child, &status, 0);
    code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
#endif
    *ms = now() - from;
    if (resets(now() - begun)) { printf("\nSTOPPED: the driver of the card reported a fault while or after `%s` ran\n", line); fflush(stdout); exit(3); }
    if (code) {
        printf("\n%s ended with %d\n", line, code);
        FILE *f = fopen("out.txt", "r");
        char told[300];
        for (int i = 0; f && i < 8 && fgets(told, sizeof told, f); i++) printf("    %s", told);
        if (f) fclose(f);
        fflush(stdout);
    }
    return code;
}

static void learn(Table *t, const char *key, double value) {
    int i = 0;
    while (i < t->count && strcmp(t->names[i], key)) i++;
    if (i == KEYS) return;
    if (i == t->count) snprintf(t->names[t->count++], sizeof t->names[i], "%s", key);
    if (t->turns[i] == TURNS) return;
    int k = t->turns[i]++;
    for (; k && t->all[i][k - 1] > value; k--) t->all[i][k] = t->all[i][k - 1];
    t->all[i][k] = value;
}

static int find(Table *t, const char *key) {
    for (int i = 0; i < t->count; i++) if (!strcmp(t->names[i], key)) return i;
    return -1;
}

static int read_line(Table *t, const char *before, const char *only) {
    static char line[8192];
    FILE *f = fopen("measured.txt", "r");
    if (!f || !fgets(line, sizeof line, f)) { if (f) fclose(f); printf("\nnothing was measured: the layer was not loaded\n"); return 0; }
    fclose(f);
    for (char *at = strchr(line, ','); at; ) {
        char key[32], full[48];
        double value;
        if (sscanf(at, ",\"%31[a-z_]\":%lf", key, &value) == 2 && (!only || strstr(only, key) || (!strncmp(only, "part_", 5) && !strncmp(key, "part_", 5)))) {
            snprintf(full, sizeof full, "%s%s", before, key);
            learn(t, full, value);
        }
        at = strchr(at + 1, ',');
    }
    return 1;
}

static unsigned char *bytes_of(const char *file, long *count) {
    FILE *f = fopen(file, "rb");
    if (!f) return NULL;
    fseek(f, 0, SEEK_END);
    *count = ftell(f);
    rewind(f);
    unsigned char *all = malloc((size_t)*count + 1);
    if (fread(all, 1, (size_t)*count, f) != (size_t)*count) *count = 0;
    fclose(f);
    return all;
}

static uint64_t mark_of(const unsigned char *all, long count, int is_swapped) {
    uint64_t h = 14695981039346656037u;
    for (long i = 0; i < count; i++) h = (h ^ all[is_swapped && i % 4 < 3 ? i - i % 4 + 2 - i % 4 : i]) * 1099511628211u;
    return h;
}

static int agrees(const Set *s, const char *a, const char *b, int is_swapped) {
    char one[64], other[64];
    snprintf(one, sizeof one, "%s-%s.raw", s->name, a), snprintf(other, sizeof other, "%s-%s.raw", s->name, b);
    long n = 0, k = 0;
    unsigned char *x = bytes_of(one, &n), *y = bytes_of(other, &k);
    if (!x || !y || n != k || !n) { printf("pictures of %s and %s cannot be compared\n", a, b); free(x), free(y); return 0; }
    long differ = 0, more = 0, lit = 0;
    int greatest = 0;
    for (long i = 0; i + 4 <= n; i += 4) {
        int most = 0;
        for (int c = 0; c < 4; c++) {
            int d = abs(x[i + c] - y[i + (is_swapped && c < 3 ? 2 - c : c)]);
            if (d > most) most = d;
        }
        differ += most > 0, more += most > 2, lit += x[i] || x[i + 1] || x[i + 2];
        if (most > greatest) greatest = most;
    }
    int is_same = more * 1000 <= n / 4 && lit;
    printf("picture of %s (%016llx) against %s (%016llx): %ld of %ld pixels differ, %ld by more than 2, greatest %d; %ld are not black: %s\n", a, (unsigned long long)mark_of(x, n, is_swapped), b, (unsigned long long)mark_of(y, n, 0), differ, n / 4, more, greatest, lit, is_same ? "same" : "DIFFERENT");
    free(x), free(y);
    return is_same;
}

int main(int argc, char **argv) {
    int turns = 5, frames = 0, limit = 60, is_trying = 0;
    const char *only = NULL, *size = NULL, *moves = NULL;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--without-log")) needs_log = 0;
        else if (!strcmp(argv[i], "--tries")) is_trying = 1;
        else if (i + 1 < argc && !strcmp(argv[i], "--ways")) {
            way_count = 0, ways = named;
            for (char *w = strtok(argv[++i], ","); w && way_count < WAYS; w = strtok(NULL, ",")) {
                static char programs[WAYS][32], folders[WAYS][32];
                char *tried = strchr(w, '+'), *swapped = strchr(w, '@');
                char *end = swapped ? swapped : tried;
                snprintf(programs[way_count], sizeof *programs, "%.*s", end ? (int)(end - w) : 31, w);
                if (swapped) snprintf(folders[way_count], sizeof *folders, "%.*s", tried ? (int)(tried - swapped - 1) : 31, swapped + 1);
                named[way_count] = (Way){ w, programs[way_count], swapped ? folders[way_count] : NULL, tried ? tried + 1 : NULL }, way_count++;
            }
        }
        else if (i + 1 < argc && !strcmp(argv[i], "--turns")) turns = atoi(argv[++i]);
        else if (i + 1 < argc && !strcmp(argv[i], "--frames")) frames = atoi(argv[++i]);
        else if (i + 1 < argc && !strcmp(argv[i], "--limit")) limit = atoi(argv[++i]);
        else if (i + 1 < argc && !strcmp(argv[i], "--only")) only = argv[++i];
        else if (i + 1 < argc && !strcmp(argv[i], "--size")) size = argv[++i];
        else if (i + 1 < argc && !strcmp(argv[i], "--moves")) moves = argv[++i];
        else { printf("turns [--only scene|swarm|filters|damage] [--turns 5] [--frames n] [--size \"..\"] [--moves n] [--limit seconds] [--without-log] [--tries] [--ways dream,c]\n"); return 1; }
    }
    char here[1024];
#ifdef _WIN32
    GetModuleFileNameA(NULL, here, sizeof here);
    *strrchr(here, '\\') = 0;
    SetCurrentDirectoryA(here);
    SetPriorityClass(GetCurrentProcess(), NORMAL_PRIORITY_CLASS);
#else
    if (!getcwd(here, sizeof here)) return 1;
#endif
    set("VK_ADD_LAYER_PATH", here);
    set("MEASURE", "measured.txt");
    printf("%d events of the driver in the last two hours before the start\n", resets(7200000));
    for (size_t k = 0; k < COUNT(sets); k++) {
        const Set *s = &sets[k];
        if (only && strcmp(only, s->name)) continue;
        const char *large = size ? size : s->size, *last = moves ? moves : s->file;
        int often = frames ? frames : s->frames;
        if (is_trying) for (ways = tries[k], way_count = 0; way_count < WAYS && ways[way_count].name;) way_count++;
        static Table all[WAYS];
        memset(all, 0, sizeof all);
        char program[64], picture[64], rest[256], count[32];
        double ms;
        int ends[WAYS];
        for (size_t w = 0; w < WAYS; w++) ends[w] = 1;
        for (size_t w = 0; w < way_count; w++) {
            snprintf(program, sizeof program, "%s", program_of(s, w));
            snprintf(picture, sizeof picture, "%s-%s", s->name, ways[w].name);
            snprintf(rest, sizeof rest, "%s.raw", picture);
            remove(rest);
            snprintf(rest, sizeof rest, "%s 1", large);
            if (run(program, rest, limit, &ms)) { ends[w] = 0; continue; }
            if (!is_changed(w)) learn(&all[w], "cold_start_ms", ms);
            snprintf(rest, sizeof rest, "%s 45 %s.raw %s", large, picture, last);
            if (run(program, rest, limit, &ms)) ends[w] = 0;
        }
        printf("\n%s %s, %d frames, least and middle of %d turns; pictures are frame 45, read from the texture that was drawn\n", s->name, large, often, turns);
        int are_same = 1;
        for (size_t w = 1; w < way_count; w++) are_same &= agrees(s, ways[0].name, ways[w].name, s->is_swapped && is_by_hand(ways[w].program) && !is_by_hand(ways[0].program));
        if (ways == sides) are_same &= agrees(s, "c", "wgpu", 0);
        if (!are_same) printf("NOT COMPARABLE: the times below are of programs that do not draw the same\n");
        fflush(stdout);
        for (int t = 0; t < turns; t++) for (size_t i = 0; i < way_count; i++) {
            size_t w = (i + (size_t)t) % way_count;
            if (!ends[w]) continue;
            snprintf(program, sizeof program, "%s", program_of(s, w));
            snprintf(rest, sizeof rest, "%s 1", large);
            if (!is_trying) {
                if (run(program, rest, limit, &ms)) { ends[w] = 0; continue; }
                if (!is_changed(w)) learn(&all[w], "start_ms", ms);
            }
            snprintf(count, sizeof count, "%d", often);
            snprintf(rest, sizeof rest, "%s %d x.raw %s", large, often, last);
            if (!*last) snprintf(rest, sizeof rest, "%s %d", large, often);
            set("VK_INSTANCE_LAYERS", "VK_LAYER_DREAM_measure"), set("MEASURE_FRAMES", count);
            remove("measured.txt");
            int is_fine = !run(program, rest, limit, &ms) && read_line(&all[w], "", NULL);
            if (is_fine && !is_trying) {
                set("MEASURE_ALONE", "1"), remove("measured.txt");
                is_fine = !run(program, rest, limit, &ms) && read_line(&all[w], "own_", "work_us");
                set("MEASURE_ALONE", NULL);
            }
            if (is_fine) {
                set("MEASURE_PARTS", "1"), remove("measured.txt");
                is_fine = !run(program, rest, limit, &ms) && read_line(&all[w], "", "part_");
                set("MEASURE_PARTS", NULL);
            }
            if (is_fine && !t && !is_trying) {
                set("MEASURE_COUNTS", "1"), set("MEASURE_FRAMES", "20"), remove("measured.txt");
                snprintf(rest, sizeof rest, "%s 20 x.raw %s", large, last);
                if (!*last) snprintf(rest, sizeof rest, "%s 20", large);
                Table more = { 0 };
                if (!run(program, rest, limit, &ms)) read_line(&more, "", NULL);
                for (int j = 0; j < more.count; j++) {
                    int is_known = !!strstr(more.names[j], "_ticks");
                    for (size_t q = 0; q < COUNT(few); q++) is_known |= !strcmp(few[q], more.names[j]);
                    if (!is_known) learn(&all[w], more.names[j], more.all[j][0]);
                }
                set("MEASURE_COUNTS", NULL);
            }
            if (!is_fine) ends[w] = 0;
            set("VK_INSTANCE_LAYERS", NULL), set("MEASURE_FRAMES", NULL);
        }
        for (size_t w = 0; w < way_count; w++) if (!ends[w]) printf("%s-%s did not end as it should: its numbers are of the turns before\n", s->name, ways[w].name);
        set("MEASURE_SWAP", NULL), set("MEASURE_TRY", NULL);
        printf("%-18s", "");
        for (size_t w = 0; w < way_count; w++) printf("%16s", ways[w].name);
        for (size_t w = 0; w < way_count; w++) printf("%9s middle", ways[w].name);
        size_t fullest = 0;
        for (size_t w = 1; w < way_count; w++) if (all[w].count > all[fullest].count) fullest = w;
        for (int j = 0; j < all[fullest].count; j++) {
            printf("\n%-18s", all[fullest].names[j]);
            for (int is_middle = 0; is_middle < 2; is_middle++) for (size_t w = 0; w < way_count; w++) {
                int v = find(&all[w], all[fullest].names[j]);
                if (v < 0 || (is_middle && all[w].turns[v] < 2)) printf("%16s", "");
                else printf("%16.2f", all[w].all[v][is_middle ? all[w].turns[v] / 2 : 0]);
            }
        }
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
