#include "resident.h"

typedef void (*Callback)(void *, unsigned, void *);

unsigned _tls_index;
__attribute__((section(".tls"))) char _tls_start[8] = {0};
__attribute__((section(".tls$ZZZ"))) char _tls_end[8] = {0};
__attribute__((section(".CRT$XLA"))) Callback first_callback = 0;
__attribute__((section(".CRT$XLZ"))) Callback last_callback = 0;
const struct {
	void *start, *end, *index;
	const void *callbacks;
	unsigned zeros, flags;
} _tls_used = {_tls_start, _tls_end, &_tls_index, &first_callback + 1, 0, 0};

int begin(void) { return resident_words(10) == 60 && resident_visits() == 101 && resident_visits() == 102 ? 7 : 1; }
