/* Differential test of form_frame_zero.o against memset(0) on a 4 KiB frame,
   with guard words on both sides that must stay untouched. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
void form_frame_zero(uint64_t frame_word);
static uint64_t buf[3 * 512] __attribute__((aligned(4096)));
int main(void) {
  uint64_t seed = 0x9E3779B97F4A7C15ull, fails = 0;
  for (int it = 0; it < 2000; it++) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    uint64_t off = seed % 1024; /* any 8-aligned base, not only page-aligned */
    for (int i = 0; i < 3 * 512; i++) buf[i] = seed * (i + 1) | 1;
    uint64_t want[3 * 512]; memcpy(want, buf, sizeof want);
    memset(want + off, 0, 4096);
    volatile uint64_t k1 = it, k2 = seed;
    uint64_t a = k1, b = k2;
    form_frame_zero((uint64_t)(buf + off) / 8);
    if (a != k1 || b != k2 || memcmp(want, buf, sizeof want)) fails++;
  }
  printf("x64 form_frame_zero: 2000 cases, %llu failures\n", (unsigned long long)fails);
  return fails != 0;
}
