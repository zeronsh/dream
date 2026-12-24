#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>
#include "signals.h"

#define MOST 32
#define MUST(what) do { if (!(what)) { printf("line %d: not %s, signal %d, %s\n", __LINE__, #what, (int)came, heard); fflush(stdout); _exit(1); } } while (0)

static char heard[256];
static struct sigaction own[MOST];
static volatile sig_atomic_t came;
static sigjmp_buf back;

static void on_any(int n, siginfo_t *info, void *context) {
    (void)info;
    (void)context;
    came = n;
    siglongjmp(back, 1);
}

static void hear(const char *text) { strncpy(heard, text, sizeof heard - 1); }

static void same_as_before(const char *when) {
    for (int n = 1; n < MOST; n++) {
        struct sigaction now;
        if (sigaction(n, NULL, &now)) continue;
        if (now.sa_sigaction != own[n].sa_sigaction || now.sa_flags != own[n].sa_flags) {
            printf("signal %d has another handler %s\n", n, when);
            exit(1);
        }
    }
    sigset_t blocked;
    sigprocmask(SIG_SETMASK, NULL, &blocked);
    for (int n = 1; n < MOST; n++) MUST(!sigismember(&blocked, n));
}

static void use(const char *how) {
    int32_t list[3] = {4, 5, 6}, out = 0;
    pick_on_panic(hear);
    same_as_before("after the first call");
    MUST(pick(list, 3, 2, &out) == 0 && out == 6);
    MUST(pick(list, 3, 3, &out) == -1 && strstr(heard, "index out of bounds at signals.dream:"));
    same_as_before("after a panic");
    MUST(share(0, 9, &out) == -1 && strstr(heard, "division by zero"));
    MUST(share(-1, INT32_MIN, &out) == -1 && strstr(heard, "integer overflow"));
    MUST(share(3, 9, &out) == 0 && out == 3);
    MUST(total(100000) == 4999950000);
    same_as_before("after work on all cores");
    MUST(child(&out) == 0 && out == 7);
    same_as_before("after a child");
    if (!strcmp(how, "far")) read_byte(16);
    if (!strcmp(how, "deep")) dive();
    if (!strcmp(how, "none")) read_byte(16);
}

int main(int argc, char **argv) {
    const char *how = argc > 1 ? argv[1] : "";
    struct rlimit few = {0, 0};
    setrlimit(RLIMIT_CORE, &few);
    int faults[] = {SIGILL, SIGTRAP, SIGFPE, SIGSEGV, SIGBUS, SIGABRT, SIGPIPE, SIGINT, SIGTERM, SIGUSR1, SIGCHLD};
    static char aside[1 << 16];
    stack_t stack = {.ss_sp = aside, .ss_size = sizeof aside};
    sigaltstack(&stack, NULL);
    for (size_t i = 0; strcmp(how, "none") && i < sizeof faults / sizeof *faults; i++) {
        struct sigaction act = {.sa_flags = SA_SIGINFO | (faults[i] == SIGCHLD ? 0 : SA_ONSTACK)};
        act.sa_sigaction = on_any;
        if (faults[i] == SIGCHLD) act = (struct sigaction){.sa_handler = SIG_DFL};
        sigaction(faults[i], &act, NULL);
    }
    for (int n = 1; n < MOST; n++) sigaction(n, NULL, &own[n]);
    if (sigsetjmp(back, 1) == 0) use(how);
    if (*how) MUST(came == SIGSEGV || came == SIGBUS || came == SIGABRT);
    same_as_before("at the end");
    printf("ok %d\n", came != 0);
}
