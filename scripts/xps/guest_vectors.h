/* Freestanding helpers for the two disposable guest test callers only. */
#include <stddef.h>
#include <stdint.h>

void *memcpy(void *to, const void *from, size_t n) {
    uint8_t *d = to;
    const uint8_t *s = from;
    for (size_t i = 0; i < n; ++i) d[i] = s[i];
    return to;
}

void *memset(void *to, int value, size_t n) {
    uint8_t *d = to;
    for (size_t i = 0; i < n; ++i) d[i] = (uint8_t)value;
    return to;
}

int memcmp(const void *left, const void *right, size_t n) {
    const uint8_t *a = left, *b = right;
    for (size_t i = 0; i < n; ++i) if (a[i] != b[i]) return (int)a[i] - b[i];
    return 0;
}

static long invoke(long number, long a, long b, long c) {
    __asm__ volatile("syscall" : "+a"(number) : "D"(a), "S"(b), "d"(c) : "rcx", "r11", "cc", "memory");
    return number;
}

static int row(const char *key, unsigned code) {
    char line[64];
    size_t n = 0;
    while (*key) line[n++] = *key++;
    for (int i = 60; i >= 0; i -= 4) line[n++] = "0123456789abcdef"[((uint64_t)code >> i) & 15];
    line[n++] = '\n';
    return invoke(1,1,(long)line,n) != (long)n;
}

__attribute__((noreturn)) static void finish(int failed) {
    const char done[] = "FORM CONTROL DONE\n";
    if (!failed) failed = invoke(1,1,(long)done,sizeof(done)-1) != sizeof(done)-1;
    long delay[2] = {1,0};
    invoke(35,(long)delay,0,0);
    invoke(60,failed,0,0);
    __builtin_unreachable();
}
