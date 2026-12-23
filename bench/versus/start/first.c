#define _GNU_SOURCE
#include <arpa/inet.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static double now(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return t.tv_sec * 1e6 + t.tv_nsec / 1e3;
}

static int order(const void *a, const void *b) { return (*(double *)a > *(double *)b) - (*(double *)a < *(double *)b); }

static double first_output(char *program) {
    int ends[2];
    if (pipe2(ends, O_CLOEXEC)) exit(1);
    double from = now();
    pid_t child = vfork();
    if (!child) {
        dup2(ends[1], 1);
        execl(program, program, (char *)0);
        _exit(127);
    }
    close(ends[1]);
    char text[64];
    ssize_t n = read(ends[0], text, sizeof text);
    double took = now() - from;
    int status;
    waitpid(child, &status, 0);
    close(ends[0]);
    if (n < 5 || status) { fprintf(stderr, "no output\n"); exit(1); }
    return took;
}

static double first_answer(char *program, int port) {
    char number[16];
    sprintf(number, "%d", port);
    struct sockaddr_in at = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    double from = now();
    pid_t child = vfork();
    if (!child) {
        execl(program, program, number, "1", (char *)0);
        _exit(127);
    }
    int fd;
    for (;;) {
        fd = socket(AF_INET, SOCK_STREAM, 0);
        if (!connect(fd, (struct sockaddr *)&at, sizeof at)) break;
        close(fd);
        if (now() - from > 5e6) { fprintf(stderr, "no answer\n"); exit(1); }
        usleep(10);
    }
    static const char request[] = "GET /plaintext HTTP/1.1\r\nHost: localhost\r\n\r\n";
    char text[4096];
    if (write(fd, request, sizeof request - 1) < 0) exit(1);
    ssize_t n = read(fd, text, sizeof text);
    double took = now() - from;
    if (n < 12 || memcmp(text, "HTTP/1.1 200", 12)) { fprintf(stderr, "wrong answer\n"); exit(1); }
    kill(child, SIGKILL);
    waitpid(child, 0, 0);
    close(fd);
    return took;
}

int main(int argc, char **argv) {
    int count = atoi(argv[2]), port = argc > 3 ? atoi(argv[3]) : 0;
    double *all = malloc(count * sizeof *all);
    for (int i = 0; i < count; i++) all[i] = port ? first_answer(argv[1], port + i) : first_output(argv[1]);
    qsort(all, count, sizeof *all, order);
    printf("%.2f %.2f\n", all[count / 2], all[count * 99 / 100]);
}
