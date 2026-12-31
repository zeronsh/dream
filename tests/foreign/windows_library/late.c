#include "resident.h"
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <stdio.h>

#define EXPECT(is) do { if (!(is)) { printf("line %d: %s, error %lu\n", __LINE__, #is, GetLastError()); fflush(stdout); TerminateProcess(GetCurrentProcess(), 1); } } while (0)

#ifdef PLUGIN
static __thread int own = 41;

__declspec(dllexport) int64_t visits(void) { return own++ < 41 ? -1 : resident_visits(); }
__declspec(dllexport) size_t across(size_t (*looks)(size_t)) { return resident_across_cores(12, 20, looks); }
#else
enum { RUNNING = 6, TIMES = 12 };
static int64_t (*volatile visits)(void);
static HANDLE begin[RUNNING], done[RUNNING];
static size_t looks(size_t i) { return i + 1; }

static DWORD WINAPI runs_already(void *given) {
	int n = (int)(intptr_t)given;
	for (int time = 0; time < TIMES; time++) {
		WaitForSingleObject(begin[n], INFINITE);
		for (int64_t i = 1; i <= 3 + n; i++) EXPECT(visits() == 100 + i);
		SetEvent(done[n]);
	}
	return 0;
}

static int regions(void) {
	MEMORY_BASIC_INFORMATION b;
	void *last = 0;
	int count = 0;
	for (char *p = 0; VirtualQuery(p, &b, sizeof b); p = (char *)b.BaseAddress + b.RegionSize) {
		if (b.State != MEM_FREE && b.Type == MEM_PRIVATE && b.AllocationBase != last) count++, last = b.AllocationBase;
	}
	return count;
}

int main(void) {
	int before = 0;
	for (int i = 0; i < RUNNING; i++) {
		begin[i] = CreateEventA(0, FALSE, FALSE, 0);
		done[i] = CreateEventA(0, FALSE, FALSE, 0);
		CloseHandle(CreateThread(0, 0, runs_already, (void *)(intptr_t)i, 0, 0));
	}
	Sleep(50);
	for (int time = 0; time < TIMES; time++) {
		HMODULE plugin = LoadLibraryA("plugin.dll");
		EXPECT(plugin);
		visits = (int64_t (*)(void))(void *)GetProcAddress(plugin, "visits");
		size_t (*across)(size_t (*)(size_t)) = (size_t (*)(size_t (*)(size_t)))(void *)GetProcAddress(plugin, "across");
		EXPECT(visits && across);
		for (int i = 0; i < RUNNING; i++) SetEvent(begin[i]);
		EXPECT(WaitForMultipleObjects(RUNNING, done, TRUE, INFINITE) == WAIT_OBJECT_0);
		EXPECT(visits() == 101 && across(looks) == 0);
		EXPECT(FreeLibrary(plugin) && !GetModuleHandleA("plugin.dll"));
		if (time == 3) before = regions();
	}
	int after = regions();
	if (after > before + 8) return printf("%d regions of memory after 4 times, %d after %d\n", before, after, TIMES), 1;
	puts("ok");
	return 0;
}
#endif
