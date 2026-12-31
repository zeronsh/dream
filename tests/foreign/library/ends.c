#include "ends.h"
#include <stdio.h>
#include <stdlib.h>

enum { FIRST_TURNS = 20, HOSTS = 4, MOST_MEGABYTES = 24 };

#ifdef _WIN32
#include <windows.h>
typedef HANDLE thread;
static DWORD WINAPI calls(void *call) { return ((size_t (*)(void))call)() == 120 ? 0 : 1; }
static thread begin(size_t (*call)(void)) { return CreateThread(0, 0, calls, (void *)call, 0, 0); }
static int is_right(thread t) {
	DWORD wrong = 1;
	WaitForSingleObject(t, INFINITE);
	GetExitCodeThread(t, &wrong);
	CloseHandle(t);
	return !wrong;
}
static size_t held(void) {
	MEMORY_BASIC_INFORMATION here;
	size_t sum = 0;
	for (char *at = 0; VirtualQuery(at, &here, sizeof here); at = (char *)here.BaseAddress + here.RegionSize)
		if (here.State == MEM_COMMIT && here.Type == MEM_PRIVATE) sum += here.RegionSize;
	return sum >> 10;
}
#else
#include <pthread.h>
#include <unistd.h>
typedef pthread_t thread;
static void *calls(void *call) { return ((size_t (*)(void))call)() == 120 ? 0 : call; }
static thread begin(size_t (*call)(void)) {
	thread t;
	if (pthread_create(&t, 0, calls, (void *)call)) abort();
	return t;
}
static int is_right(thread t) {
	void *wrong = 0;
	return !pthread_join(t, &wrong) && !wrong;
}
#ifdef __linux__
static size_t held(void) {
	size_t pages[6] = {0};
	FILE *f = fopen("/proc/self/statm", "r");
	if (!f) abort();
	for (int i = 0; i < 6; i++) if (fscanf(f, "%zu", &pages[i]) != 1) abort();
	fclose(f);
	return pages[5] * (sysconf(_SC_PAGESIZE) >> 10);
}
#else
static size_t held(void) {
	char asked[64];
	size_t sum = 0;
	snprintf(asked, sizeof asked, "ps -o rss= -p %d", (int)getpid());
	FILE *f = popen(asked, "r");
	if (!f || fscanf(f, "%zu", &sum) != 1) abort();
	pclose(f);
	return sum;
}
#endif
#endif

static int turn(size_t (*call)(void), int from_threads) {
	if (!from_threads) return call() == 120;
	thread all[HOSTS];
	int right = 1;
	for (int i = 0; i < HOSTS; i++) all[i] = begin(call);
	for (int i = 0; i < HOSTS; i++) right &= is_right(all[i]);
	return right;
}

int main(int count, char **given) {
	int turns = count > 1 ? atoi(given[1]) : 1000;
	const struct { const char *name; size_t (*call)(void); } things[] = {{"Cores", ends_cores}, {"tasks", ends_tasks}, {"threads", ends_threads}, {"texts", ends_texts}};
	int wrong = 0;
	for (int i = 0; i < 8; i++) {
		size_t (*call)(void) = things[i / 2].call;
		for (int t = 0; t < FIRST_TURNS; t++) wrong |= !turn(call, i % 2);
		size_t before = held();
		for (int t = 0; t < turns; t++) wrong |= !turn(call, i % 2);
		size_t after = held(), kept = after > before ? (after - before) >> 10 : 0;
		if (kept > MOST_MEGABYTES) wrong = 1, printf("%s that end%s keep %zu MB\n", things[i / 2].name, i % 2 ? " in threads of the host" : "", kept);
	}
	puts(wrong ? "wrong" : "ok");
	return wrong;
}
