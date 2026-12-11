/* Differential test of form_bulk_copy.o against memcpy semantics.
   Callee-saved registers are checked by calling through a clobber-sensitive
   loop (the compiler keeps live values in rbx/rbp/r12-r15 across the call). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
void form_bulk_copy(uint64_t dst_word, uint64_t src_word, uint64_t n);
static uint64_t buf[2][4096] __attribute__((aligned(8)));
int main(void) {
  uint64_t seed = 88172645463325252ull, fails = 0;
  for (int it = 0; it < 20000; it++) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    uint64_t n = seed % 1024, so = (seed >> 10) % 1024, d0 = (seed >> 20) % 1024;
    for (int i = 0; i < 4096; i++) { buf[0][i] = seed * (i + 1); buf[1][i] = ~seed + i; }
    uint64_t want[4096]; memcpy(want, buf[1], sizeof want);
    memcpy(want + d0, buf[0] + so, n * 8);
    volatile uint64_t k1 = it, k2 = seed, k3 = n * 3;
    uint64_t a = k1, b = k2, c = k3;
    form_bulk_copy((uint64_t)(buf[1] + d0) / 8, (uint64_t)(buf[0] + so) / 8, n);
    if (a != k1 || b != k2 || c != k3 || memcmp(want, buf[1], sizeof want)) fails++;
  }
  printf("x64 form_bulk_copy: 20000 cases, %llu failures\n", (unsigned long long)fails);
  return fails != 0;
}
