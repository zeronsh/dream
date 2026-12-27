#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define EXPECT(is) do { if (!(is)) { printf("line %d: %s, error %lu\n", __LINE__, #is, GetLastError()); fflush(stdout); TerminateProcess(GetCurrentProcess(), 1); } } while (0)
enum { THREADS = 12, ROUNDS = 40, PAGE = 4096, ROOM = 1 << 20 };

typedef struct {
	HMODULE at;
	int64_t (*count_a_call)(void);
	int64_t (*visit)(void);
	int64_t (*wrong_visits)(size_t);
	int32_t (*show)(int32_t);
	size_t (*sum)(size_t);
	void (*poke)(uint8_t *);
	int32_t (*divided)(int32_t, int32_t);
	void (*call)(void (*)(void));
	int64_t (*deep)(int64_t);
	int32_t *shown;
} Guest;

static uint8_t *own_room;
static volatile LONG own_faults, overflows;

static void *function(HMODULE at, const char *name) {
	void *found = (void *)GetProcAddress(at, name);
	EXPECT(found);
	return found;
}

static Guest guest(const char *file) {
	Guest g = {.at = LoadLibraryA(file)};
	EXPECT(g.at);
	EXPECT((uintptr_t)g.at >> 32);
	g.count_a_call = function(g.at, "count_a_call");
	g.visit = function(g.at, "visit");
	g.wrong_visits = function(g.at, "visits_on_threads_of_its_own");
	g.show = function(g.at, "show");
	g.sum = function(g.at, "sum_of_a_long_text");
	g.poke = function(g.at, "poke");
	g.divided = function(g.at, "divided");
	g.call = function(g.at, "call");
	g.deep = function(g.at, "deep");
	g.shown = function(g.at, "shown");
	return g;
}

static LONG CALLBACK hears(EXCEPTION_POINTERS *all) {
	const EXCEPTION_RECORD *r = all->ExceptionRecord;
	if (r->ExceptionCode == EXCEPTION_STACK_OVERFLOW) {
		InterlockedIncrement(&overflows);
		ExitThread(77);
	}
	if (r->ExceptionCode != EXCEPTION_ACCESS_VIOLATION) return EXCEPTION_CONTINUE_SEARCH;
	uint8_t *at = (uint8_t *)r->ExceptionInformation[1];
	if (at < own_room || at >= own_room + ROOM) return EXCEPTION_CONTINUE_SEARCH;
	InterlockedIncrement(&own_faults);
	return VirtualAlloc(at, 1, MEM_COMMIT, PAGE_READWRITE) ? EXCEPTION_CONTINUE_EXECUTION : EXCEPTION_CONTINUE_SEARCH;
}

static size_t sum_of(size_t bytes) {
	size_t length = 0;
	while (length < bytes) length = 2 * length + 10;
	return length / 10 * 525;
}

static size_t memory_in_use(DWORD state) {
	MEMORY_BASIC_INFORMATION here;
	size_t all = 0;
	for (uint8_t *at = 0; VirtualQuery(at, &here, sizeof here); at = (uint8_t *)here.BaseAddress + here.RegionSize)
		if (here.Type == MEM_PRIVATE && (here.State == state)) all += here.RegionSize;
	return all;
}

static DWORD WINAPI works(void *given) {
	const Guest *g = given;
	for (int i = 0; i < ROUNDS; i++) {
		EXPECT(g->visit() == 101 + i);
		size_t bytes = 1000 << i % 12;
		EXPECT(g->sum(bytes) == sum_of(bytes));
	}
	return 0;
}

static void in_threads(const Guest *g) {
	HANDLE all[THREADS];
	for (int i = 0; i < THREADS; i++) EXPECT(all[i] = CreateThread(0, 0, works, (void *)g, 0, 0));
	for (int i = 0; i < THREADS; i++) {
		WaitForSingleObject(all[i], INFINITE);
		CloseHandle(all[i]);
	}
}

static HANDLE called, may_end;
static DWORD WINAPI stays(void *given) {
	const Guest *g = given;
	EXPECT(g->visit() == 101 && g->sum(5000) == sum_of(5000));
	SetEvent(called);
	WaitForSingleObject(may_end, INFINITE);
	return 5;
}

static void unloaded_before_its_thread_ends(void) {
	Guest g = guest("guest.dll");
	EXPECT(g.count_a_call() == 1 && g.sum(9) == sum_of(9));
	HANDLE thread = CreateThread(0, 0, stays, &g, 0, 0);
	WaitForSingleObject(called, INFINITE);
	EXPECT(FreeLibrary(g.at) && !GetModuleHandleA("guest.dll"));
	SetEvent(may_end);
	WaitForSingleObject(thread, INFINITE);
	DWORD code = 0;
	EXPECT(GetExitCodeThread(thread, &code) && code == 5);
	CloseHandle(thread);
}

static int __attribute__((noinline)) goes_deeper(volatile int *from) {
	volatile int room[1000];
	room[0] = from ? from[0] + 1 : 0;
	if (room[0] < 0) return 0;
	return goes_deeper(room) + room[0];
}
static void overflows_its_stack(void) { goes_deeper(0); }
static DWORD WINAPI too_deep(void *given) {
	((const Guest *)given)->call(overflows_its_stack);
	return 0;
}
static DWORD WINAPI too_deep_within(void *given) { return (DWORD)((const Guest *)given)->deep(1000000000); }

int main(int count, char **words) {
	setvbuf(stdout, 0, _IONBF, 0);
	Guest a = guest("guest.dll");
	int is_watched = count > 1 && !strcmp(words[1], "watched");
	if (count > 1 && !strcmp(words[1], "divides")) return a.divided(7, 0);
	if (count > 1 && !strcmp(words[1], "pokes")) return a.poke((uint8_t *)64), 0;
	if (count > 1 && !strcmp(words[1], "deep")) return (int)a.deep(1000000000);
	EXPECT(a.divided(7, 2) == 3);
	HMODULE again = LoadLibraryA("guest.dll");
	EXPECT(again == a.at && FreeLibrary(again));

	EXPECT(CopyFileA("guest.dll", "other_guest.dll", FALSE));
	Guest b = guest("other_guest.dll");
	EXPECT(a.at != b.at);
	EXPECT(a.count_a_call() == 1 && a.count_a_call() == 2 && b.count_a_call() == 1);
	EXPECT(a.visit() == 101 && a.visit() == 102 && b.visit() == 101);
	EXPECT(a.show(9) == 5 && *a.shown == 9 && *b.shown == 5);

	EXPECT(own_room = VirtualAlloc(0, ROOM, MEM_RESERVE, PAGE_READWRITE));
	void *handler = AddVectoredExceptionHandler(0, hears);
	a.poke(own_room + 5 * PAGE);
	b.poke(own_room + 9 * PAGE);
	EXPECT(own_faults == 2 && own_room[5 * PAGE] == 7 && own_room[9 * PAGE] == 7);
	MEMORY_BASIC_INFORMATION here;
	EXPECT(VirtualQuery(own_room + 5 * PAGE, &here, sizeof here) && here.State == MEM_COMMIT && here.RegionSize == PAGE);

	in_threads(&a);
	in_threads(&b);
	EXPECT(a.wrong_visits(4) == 0 && b.wrong_visits(4) == 0);
	EXPECT(own_faults == 2 && a.sum(30000000) == sum_of(30000000));

	EXPECT(a.deep(2) == 5);
	for (int i = 0; i < 2; i++) {
		HANDLE deep = CreateThread(0, 1 << 20, i ? too_deep_within : too_deep, &a, 0, 0);
		WaitForSingleObject(deep, INFINITE);
		DWORD code = 0;
		EXPECT(GetExitCodeThread(deep, &code) && code == 77 && overflows == i + 1);
		CloseHandle(deep);
	}

	HMODULE before = a.at;
	EXPECT(FreeLibrary(a.at) && b.visit() == 102);
	void *taken = VirtualAlloc(before, PAGE, MEM_RESERVE, PAGE_NOACCESS);
	Guest c = guest("guest.dll");
	EXPECT(!taken || c.at != before);
	EXPECT(c.count_a_call() == 1 && c.visit() == 101 && *c.shown == 5);
	in_threads(&c);
	EXPECT(FreeLibrary(c.at) && FreeLibrary(b.at));

	called = CreateEventA(0, 0, 0, 0);
	may_end = CreateEventA(0, 0, 0, 0);
	for (int i = 0; i < 3; i++) unloaded_before_its_thread_ends();
	size_t reserved = memory_in_use(MEM_RESERVE), committed = memory_in_use(MEM_COMMIT);
	for (int i = 0; i < 20; i++) unloaded_before_its_thread_ends();
	EXPECT(memory_in_use(MEM_RESERVE) <= reserved + (64 << 10) && memory_in_use(MEM_COMMIT) <= committed + (is_watched ? 4 << 20 : 64 << 10));
	EXPECT(RemoveVectoredExceptionHandler(handler));
	puts("ok");
	return 0;
}
