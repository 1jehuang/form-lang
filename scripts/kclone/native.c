#include "kclone.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

typedef uint64_t U;
typedef U Fn(U, U, U, U, U);
extern Fn skip16, skip17, skip18, skip19, skip20, skip21, skip5, drop_store;
enum { N = 16384, PAGE = 512 };
static U region[N + 2*PAGE] __attribute__((section(".arena"), aligned(4096)));
static U *const ram = region + PAGE;
static U expected[N];
static unsigned calls;

static void protect(U *p, size_t words, int perm) {
    if (mprotect(p, words * sizeof(U), perm)) { perror("mprotect"); exit(1); }
}

/* Independent widening oracle. Compare the entire image, including slack. */
static int matches(Fn *fn, U d, U s, U n, U de, U se) {
    U ok = de <= N && se <= N && (__uint128_t)d + n <= de &&
           (__uint128_t)s + n <= se && (de <= s || se <= d);
    memcpy(expected, ram, sizeof expected);
    if (ok) memcpy(expected + d, ram + s, n * sizeof(U));
    U result = fn(d, s, n, de, se);
    return result == ok && !memcmp(expected, ram, sizeof expected);
}

static void check(U d, U s, U n, U de, U se) {
    ++calls;
    if (!matches(form_kclone, d,s,n,de,se)) {
        fprintf(stderr, "mismatch %lu %lu %lu %lu %lu\n", d,s,n,de,se);
        exit(1);
    }
}

static U random64(void) {
    static U x = 9711;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return x;
}

int main(void) {
    if ((uintptr_t)ram != 268439552) return 1;
    protect(region, PAGE, PROT_NONE);
    protect(ram + N, PAGE, PROT_NONE);
    for (U i = 0; i < N; ++i) ram[i] = random64();
    const struct { Fn *fn; U d,s,n,de,se; } faults[] = {
        {skip16, 8,0,1,N+1,4}, {skip17, 0,8,1,4,N+1},
        {skip18, 9,0,0,8,4}, {skip19, 0,9,0,4,8},
        {skip20, 8,0,3,10,4}, {skip21, 0,8,3,4,10},
        {skip5, 4,0,1,8,5}, {drop_store, 8,0,4,12,8}
    };
    for (size_t i = 0; i < sizeof faults / sizeof *faults; ++i) {
        U d = faults[i].d, s = faults[i].s, n = faults[i].n;
        U de = faults[i].de, se = faults[i].se;
        ram[d] = ~ram[s];
        if (matches(faults[i].fn,d,s,n,de,se)) {
            fprintf(stderr, "mutant %zu survived\n", i); return 1;
        }
        check(d,s,n,de,se);
    }
    protect(ram, N, PROT_NONE);
    if (form_kclone(8,0,UINT64_MAX,16,8) || form_kclone(0,1,3,4,8) ||
        form_kclone(0,8,9,8,17) || form_kclone(8,0,9,17,8) ||
        form_kclone(0,UINT64_MAX,2,4,8) || form_kclone(UINT64_MAX,0,2,8,4) ||
        form_kclone(N,0,0,N,N) != 1) return 1;
    protect(ram, N, PROT_READ | PROT_WRITE);
    check(1,1,1,2,2);
    check(0,4,0,8,9);
    check(0,0,0,0,0);
    check(N/2,0,N/2,N,N/2);
    for (U i = 0; i < N/2; ++i) ram[i] = random64();
    check(0,N/2,N/2,N/2,N);
    for (U i = 0; i < 4096; ++i) {
        U cut = random64() % (N+1), n = random64() % ((cut < N-cut ? cut : N-cut)+1);
        U lo = cut-n, hi = N-n;
        if (n) ram[lo] = ~ram[hi];
        if (i % 2) check(lo,hi,n,cut,N);
        else check(hi,lo,n,N,cut);
        check(hi,lo,n+1,N,cut);
        check(random64()%N,random64()%N,random64()%128,random64()%N,random64()%N);
        check(random64(),random64(),random64(),random64(),random64());
    }
    printf("%u differential calls, 7 inaccessible-window calls, 8 mutants killed\n", calls);
    return 0;
}
