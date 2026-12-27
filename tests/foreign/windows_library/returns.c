#include <windows.h>
#include <stdint.h>
#include <stdio.h>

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
	for (int i = 0; i < 40; i++) {
		HMODULE library = LoadLibraryA("returns.dll");
		if (!library) return printf("%d: not loaded, %lu\n", i, GetLastError()), 1;
		uint64_t (*sum)(size_t) = (uint64_t (*)(size_t))(void *)GetProcAddress(library, "sum_in_threads");
		if (sum(4) != 6) return printf("%d: a wrong sum\n", i), 1;
		if (!FreeLibrary(library)) return printf("%d: not unloaded, %lu\n", i, GetLastError()), 1;
		if (i == 7) before = regions();
	}
	int after = regions();
	if (after > before + 8) return printf("%d regions of memory after 8 times, %d after 40\n", before, after), 1;
	puts("ok");
	return 0;
}
