#include <stdint.h>

#define APIC 0xfee00000ull
#define TICKS 100

static inline void out8(uint16_t port, uint8_t v) { __asm__ volatile("outb %0, %1" : : "a"(v), "Nd"(port)); }
static inline void out16(uint16_t port, uint16_t v) { __asm__ volatile("outw %0, %1" : : "a"(v), "Nd"(port)); }
static inline uint64_t cycles(void) {
    uint32_t low, high;
    __asm__ volatile("rdtsc" : "=a"(low), "=d"(high));
    return (uint64_t)high << 32 | low;
}
static volatile uint32_t *apic(uint32_t at) { return (volatile uint32_t *)(APIC + at); }

static void print(const char *s) { while (*s) out8(0x3f8, *s++); }
static void print_number(uint64_t n) {
    char digits[21];
    int at = 20;
    digits[at] = 0;
    do { digits[--at] = '0' + n % 10; } while (n /= 10);
    print(digits + at);
}

struct gate { uint16_t low, segment, kind, middle; uint32_t high, none; };
static struct gate gates[256];
static volatile uint32_t ticks;
extern void tick_entry(void);

void tick(void) {
    ticks++;
    *apic(0x380) = 10000;
    *apic(0xb0) = 0;
}

void kernel(void) {
    uint64_t from = cycles();
    uint64_t entry = (uint64_t)tick_entry;
    gates[32] = (struct gate){ (uint16_t)entry, 8, 0x8e00, (uint16_t)(entry >> 16), (uint32_t)(entry >> 32), 0 };
    struct { uint16_t limit; uint64_t base; } __attribute__((packed)) at = { sizeof gates - 1, (uint64_t)gates };
    __asm__ volatile("lidt %0" : : "m"(at));
    out8(0x21, 0xff);
    out8(0xa1, 0xff);
    *apic(0x3e0) = 11;
    *apic(0x320) = 32;
    *apic(0xf0) = 0x1ff;
    *apic(0x380) = 10000;
    while (ticks < TICKS) __asm__ volatile("sti; hlt; cli");
    print_number(ticks);
    print(" ticks, begun at ");
    print_number(from);
    print("\n");
    out16(0x604, 0x2000);
}
