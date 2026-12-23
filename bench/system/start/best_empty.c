void _start(void)
{
#ifdef __aarch64__
    register long n __asm__("x8") = 94, a __asm__("x0") = 0;
    __asm__ volatile("svc #0" : : "r"(n), "r"(a));
#else
    __asm__ volatile("syscall" : : "a"(231), "D"(0));
#endif
    __builtin_unreachable();
}
