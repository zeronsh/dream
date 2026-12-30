#ifdef __APPLE__
#include <signal.h>
#include <unistd.h>
static void leaves(int why) { _exit(128 + why); }
#define LEAVES_NO_REPORT() signal(SIGABRT, leaves)
#else
#define LEAVES_NO_REPORT() ((void)0)
#endif
