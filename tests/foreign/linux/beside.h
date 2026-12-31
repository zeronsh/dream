#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <unistd.h>

static int number(const char *name) {
  const char *text = getenv(name);
  return text ? atoi(text) : 0;
}

static int is_refused(const char *what) {
  static int all;
  int is_first = syscall(SYS_gettid) == getpid();
  int turn = __atomic_add_fetch(&all, 1, __ATOMIC_SEQ_CST);
  if (number("SHOWS_WHERE")) fprintf(stderr, "%s %s\n", what, is_first ? "made by the program" : "made beside it");
  if (is_first) return number("REFUSED_ALWAYS");
  usleep(1000 * number("SLOW_BESIDE"));
  return number("REFUSED_BESIDE") && turn >= number("REFUSED_BESIDE");
}
