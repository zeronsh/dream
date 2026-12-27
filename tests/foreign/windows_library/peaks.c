#include "peaks.h"
#include <stdio.h>

int main(void) {
	for (size_t n = 400; n <= 1600; n *= 2) {
		uint64_t sum = lists_after_a_peak(n);
		if (sum != 7 * n + n / 40) return printf("%zu lists: %llu\n", n, (unsigned long long)sum), 1;
	}
	const struct { uint64_t (*sum)(uint64_t, size_t); uint64_t entries; size_t room; } maps[] = {
		{map_that_grows, 400000, 1200000},
		{map_that_grows, 400000, 2000000},
		{map_that_grows, 2000000, 0},
		{map_that_grows_in_an_arena, 400000, 1200000},
		{map_that_grows_in_an_arena, 3000000, 0},
	};
	for (size_t i = 0; i < sizeof maps / sizeof *maps; i++) {
		uint64_t n = maps[i].entries, sum = maps[i].sum(n, maps[i].room);
		if (sum != n * (n - 1) / 2) return printf("map %zu: %llu\n", i, (unsigned long long)sum), 1;
	}
	puts("ok");
	return 0;
}
