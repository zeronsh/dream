#include "resident.h"
#include "lodger.h"
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <process.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define EXPECT(is) do { if (!(is)) { printf("line %d: %s, error %lu\n", __LINE__, #is, GetLastError()); fflush(stdout); TerminateProcess(GetCurrentProcess(), 1); } } while (0)
enum { AT_ONCE = 8, WAVES = 30, WAITS = 60 };

static __thread DWORD own_id;
static __thread char own_text[40] = "a variable of the host";
static volatile LONG strangers;

static size_t looks(size_t i) {
	if (!own_id) own_id = GetCurrentThreadId();
	if (own_id != GetCurrentThreadId() || strcmp(own_text, "a variable of the host")) InterlockedIncrement(&strangers);
	return i + 1;
}

static size_t words(size_t count) {
	size_t sum = 0;
	char text[32];
	for (size_t i = 0; i < count; i++) sum += (size_t)sprintf(text, "word %d", (int)i);
	return sum;
}

static unsigned __stdcall comes_and_goes(void *given) {
	int n = (int)(intptr_t)given;
	looks(0);
	sprintf(own_text + 30, "%d", n % 1000);
	for (int64_t i = 1; i <= 50; i++) {
		EXPECT(resident_visits() == 100 + i);
		if (n % 2) EXPECT(lodger_visits() == 100 + i);
	}
	EXPECT(resident_words(200) == words(200) && lodger_words(100) == words(100));
	EXPECT(own_id == GetCurrentThreadId() && atoi(own_text + 30) == n % 1000);
	return 0;
}

static unsigned __stdcall crosses(void *given) {
	size_t wrong = (given ? resident_across_cores : lodger_across_cores)(24, WAITS, looks);
	if (wrong) printf("%d answers of tasks are wrong\n", (int)wrong);
	EXPECT(!wrong);
	return 0;
}

int main(int count, char **words_given) {
	if (count > 1 && !strcmp(words_given[1], "divides")) return resident_divides(1, count - 2);
	if (count > 1 && !strcmp(words_given[1], "deep")) return (int)lodger_deep(1000000000);
	looks(0);
	EXPECT(resident_calls() == 1 && resident_calls() == 2 && lodger_calls() == 1);
	EXPECT(resident_shown == 5 && resident_show(8) == 5 && resident_shown == 8 && lodger_shown == 5);
	EXPECT(resident_visits() == 101 && lodger_visits() == 101 && resident_visits() == 102);
	HANDLE all[AT_ONCE];
	for (int wave = 0; wave < WAVES; wave++) {
		for (int i = 0; i < AT_ONCE; i++) all[i] = (HANDLE)_beginthreadex(0, 0, comes_and_goes, (void *)(intptr_t)(wave * AT_ONCE + i), 0, 0);
		WaitForMultipleObjects(AT_ONCE, all, TRUE, INFINITE);
		for (int i = 0; i < AT_ONCE; i++) CloseHandle(all[i]);
	}
	for (int i = 0; i < 2; i++) all[i] = (HANDLE)_beginthreadex(0, 0, crosses, (void *)(intptr_t)i, 0, 0);
	EXPECT(WaitForMultipleObjects(2, all, TRUE, INFINITE) == WAIT_OBJECT_0);
	EXPECT(resident_visits() == 103 && lodger_visits() == 102 && own_id == GetCurrentThreadId());
	EXPECT(!strangers);
	puts("ok");
	return 0;
}
