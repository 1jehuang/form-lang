// Raw assembler is not instrumented by ASan. Place each text immediately
// before a separate unreadable page and check every final state word.
#include "driver.hpp"
#include <sys/mman.h>
#include <unistd.h>

int main() {
  const size_t page = sysconf(_SC_PAGESIZE);
  mt19937 rng(173);
  Profile eq{};
  for (auto &row : eq)
    for (auto &x : row)
      x = (Word(rng()) << 32) | rng();
  char *ends[4];
  for (auto &end : ends) {
    auto ptr = mmap(nullptr, 2 * page, PROT_READ | PROT_WRITE,
                    MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ptr == MAP_FAILED)
      return 2;
    end = static_cast<char *>(ptr) + page;
    if (mprotect(end, page, PROT_NONE))
      return 2;
    for (auto p = end - page; p != end; ++p)
      *p = char(rng());
  }
  int count = 0;
  for (int trial = 0; trial < 200; trial++) {
    array<size_t, 4> lens{};
    for (auto &n : lens)
      n = rng() % 257;
    if (trial < 16)
      for (int i = 0; i < 4; ++i)
        lens[i] = (trial >> i) & 1;
    sort(lens.begin(), lens.end());
    const char *start[4];
    const char *stops[4];
    for (int i = 0; i < 4; ++i) {
      start[i] = ends[i] - lens[i];
      stops[i] = ends[3] - lens[3] + lens[i];
    }
    for (auto k : {&nativeCode, &sysCode, &asmCode})
      for (int b = 0; b < 3; ++b) {
        Delta got[4];
        k->stagger[b](start[3], ends[3], &eq, stops, got, start[2], start[1],
                      start[0]);
        for (int i = 0; i < 4; i++) {
          Delta ref;
          k->single[b == 0 ? 0 : b + 3](start[i], ends[i], &eq, nullptr, &ref);
          if (ref.pos != got[3 - i].pos || ref.neg != got[3 - i].neg)
            return 1;
          count++;
        }
      }
  }
  for (auto p : ends)
    munmap(p - page, 2 * page);
  cout << count << " final states matched at protected endpoints\n";
}
