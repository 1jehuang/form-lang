// Differential test of form_desc_write (FormLang `descW`, sub-word accesses) against C.
#include <stdint.h>
#include <stdio.h>
#include <string.h>
void form_desc_write(uint8_t *p, uint64_t v);
static uint64_t s = 0x9e3779b97f4a7c15ull;
static uint64_t rnd(void) { s ^= s << 13; s ^= s >> 7; s ^= s << 17; return s; }
static void ref(uint8_t *p, uint64_t v) {
  uint8_t b = (uint8_t)v; uint16_t h = (uint16_t)v; uint32_t w = (uint32_t)v, d; uint16_t e;
  memcpy(p, &b, 1); memcpy(p + 2, &h, 2); memcpy(p + 4, &w, 4);
  memcpy(&d, p, 4); memcpy(p + 8, &d, 4);
  memcpy(&e, p + 4, 2); memcpy(p + 12, &e, 2);
}
int main(void) {
  enum { N = 20000, SZ = 64 };
  int bad = 0;
  for (int i = 0; i < N; i++) {
    _Alignas(8) uint8_t a[SZ], b[SZ];
    for (int k = 0; k < SZ; k++) a[k] = b[k] = (uint8_t)rnd();
    uint64_t v = rnd();
    int off = 8 * (int)(rnd() % 4);
    form_desc_write(a + off, v);
    ref(b + off, v);
    if (memcmp(a, b, SZ)) bad++;
  }
  printf("x64 form_desc_write: %d cases, %d failures\n", N, bad);
  return bad != 0;
}
