#ifdef __FreeBSD__
#define EXIT 1
#define WRITE 4
#else
#define EXIT 231
#define WRITE 1
#endif

static const char text[] = "hello\n";

void _start(void)
{
#ifdef __aarch64__
    register long n __asm__("x8") = 64, a __asm__("x0") = 1, b __asm__("x1") = (long)text, c __asm__("x2") = sizeof text - 1;
    __asm__ volatile("svc #0" : "+r"(a) : "r"(n), "r"(b), "r"(c) : "memory");
    n = 94, a = 0;
    __asm__ volatile("svc #0" : : "r"(n), "r"(a));
#else
    long n;
    __asm__ volatile("syscall" : "=a"(n) : "a"(WRITE), "D"(1), "S"(text), "d"(sizeof text - 1) : "rcx", "r11", "memory");
    __asm__ volatile("syscall" : : "a"(EXIT), "D"(0));
#endif
    __builtin_unreachable();
}
