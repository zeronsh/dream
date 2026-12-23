static const char text[] = "hello\n";

void _start(void)
{
    long n;
    __asm__ volatile("syscall" : "=a"(n) : "a"(1), "D"(1), "S"(text), "d"(sizeof text - 1) : "rcx", "r11", "memory");
    __asm__ volatile("syscall" : : "a"(231), "D"(0));
    __builtin_unreachable();
}
