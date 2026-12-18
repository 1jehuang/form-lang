/* Differential test of form_copy_from_user.o and its __ex_table fixup entry.
   The SIGSEGV handler plays the kernel #PF handler: it resolves the object's
   relative entries { insn, fixup, write } and, iff the faulting rip is an entry's
   insn, resumes at its fixup (like rust-kernel fault::recovery_target). The source
   has an unreadable (PROT_NONE) page; each case copies n quadwords from a random
   offset and compares the returned count and the whole destination against the
   reference: copy up to the first unreadable quadword, return n - copied.
   Exit 0 pass, 1 mismatch, 3 unhandled fault (no entry for rip). */
#define _GNU_SOURCE
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>

uint64_t form_copy_from_user(uint64_t *dst, const uint64_t *src, uint64_t n);
struct ex { int32_t insn, fixup, write; };
extern const struct ex __start___ex_table[], __stop___ex_table[];

static uintptr_t fault_addr;
static long faults;
static void on_segv(int sig, siginfo_t *si, void *ctx) {
  (void)sig;
  ucontext_t *uc = ctx;
  uintptr_t rip = uc->uc_mcontext.gregs[REG_RIP];
  for (const struct ex *e = __start___ex_table; e < __stop___ex_table; e++)
    if ((uintptr_t)&e->insn + e->insn == rip && !e->write) {
      fault_addr = (uintptr_t)si->si_addr;
      faults++;
      uc->uc_mcontext.gregs[REG_RIP] = (uintptr_t)&e->fixup + e->fixup;
      return;
    }
  static const char m[] = "unhandled fault: no fixup entry\n";
  write(2, m, sizeof m - 1);
  _exit(3);
}

#define PW 512 /* quadwords per page */
int main(void) {
  struct sigaction sa = {0};
  sa.sa_sigaction = on_segv;
  sa.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &sa, 0);
  long ne = __stop___ex_table - __start___ex_table;
  if (ne > 1) { puts("expected one fixup entry"); return 1; }
  /* The no-table mutant must reach the user load without reading an absent entry. */
  if (ne == 1) {
    const struct ex *e = __start___ex_table;
    const uint8_t *ip = (const uint8_t *)((uintptr_t)&e->insn + e->insn);
    if ((uintptr_t)ip - (uintptr_t)form_copy_from_user != 0x1d || ip[0] != 0x48 || ip[1] != 0x8b || ip[2] != 0x06) {
      puts("fixup insn is not the user load mov rax,[rsi]"); return 1;
    }
  }
  /* src: pages 0,1 readable, page 2 PROT_NONE, page 3 readable */
  uint64_t *src = mmap(0, 4 * 4096, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (src == MAP_FAILED) return 1;
  for (int i = 0; i < 4 * PW; i++) src[i] = 0xA5A5000000000000ull ^ (uint64_t)i * 0x9E3779B97F4A7C15ull;
  mprotect(src + 2 * PW, 4096, PROT_NONE);
  static uint64_t dst[4 * PW + 16], want[4 * PW + 16];
  uint64_t seed = 0x243F6A8885A308D3ull, fails = 0, partial = 0;
  for (int it = 0; it < 4000; it++) {
    seed ^= seed << 13; seed ^= seed >> 7; seed ^= seed << 17;
    uint64_t off = seed % (3 * PW), n = (seed >> 20) % (PW + 64);
    if (off + n > 4 * PW) n = 4 * PW - off;
    if (it % 7 == 0) n = 0;
    for (int i = 0; i < 4 * PW + 16; i++) dst[i] = want[i] = ~(uint64_t)i ^ seed;
    uint64_t j = 0;
    while (j < n && !(off + j >= 2 * PW && off + j < 3 * PW)) { want[8 + j] = src[off + j]; j++; }
    long f0 = faults;
    uint64_t r = form_copy_from_user(dst + 8, src + off, n);
    int bad = r != n - j || memcmp(dst, want, sizeof dst);
    if (j < n) { partial++; bad |= faults != f0 + 1 || fault_addr != (uintptr_t)(src + off + j); }
    else bad |= faults != f0;
    if (bad && fails++ < 5)
      printf("mismatch: off %llu n %llu ret %llu want %llu\n", (unsigned long long)off,
             (unsigned long long)n, (unsigned long long)r, (unsigned long long)(n - j));
  }
  printf("x64 form_copy_from_user: 4000 cases (%llu faulting), %llu failures\n",
         (unsigned long long)partial, (unsigned long long)fails);
  return fails != 0;
}
