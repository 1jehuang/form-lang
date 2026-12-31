/* Guest-only Linux x86-64 ABI regression for the disposable Form RAM shell.
 * No libc, host execution, affinity API, procfs, files, devices or network.
 * ap_threads.py links the dedicated CPL3 loop at 0x500000 for QMP sampling.
 */
#include <asm/unistd.h>

typedef unsigned long u64;
typedef unsigned __int128 mask_t;
typedef unsigned int u32;
enum { JOBS = 20, BLOCKS = 3072, STEPS = 32768, STACK = 16384 };
#define TAG 0x4150544800000000UL
#define HOLE 0x480000UL /* Deliberately unmapped hole inside this test ELF's span. */
#define LOAD(x) __atomic_load_n(&(x), __ATOMIC_ACQUIRE)

struct job {
    u64 fs, gs;
    u32 tid, delivered;
    u64 low, high;
} __attribute__((aligned(64)));
static struct job jobs[JOBS];
static unsigned char stacks[JOBS - 1][STACK] __attribute__((aligned(16)));
static u64 total;

/* Enter a new stack only in the child. clone flags: VM, FS, FILES, SIGHAND,
 * THREAD, SETTLS, PARENT_SETTID and CHILD_CLEARTID. %r8 is both the FS base
 * and the independent child argument. A returning child is a test failure. */
extern long spawn(struct job *, void *, u32 *);
extern void restore(void), illegal(void), page(u64);
extern const char after_illegal[], after_page[];
asm(".text\n"
    "_start: mov %rsp,%rdi; and $-16,%rsp; call run; ud2\n"
    ".global _start\n"
    "spawn: mov %rdi,%r8; mov %rdx,%r10; mov $0x390f00,%edi; mov $56,%eax\n"
    " syscall; test %rax,%rax; jnz 1f; mov %r8,%rdi; call child; ud2\n"
    "1: ret\n"
    "restore: mov $15,%eax; syscall; ud2\n"
    "illegal: ud2\nafter_illegal: ret\n"
    "page: mov (%rdi),%eax\nafter_page: ret\n");

/* No calls, system calls or shared polling in this window. Sample CPUID.1
 * repeatedly since a worker may migrate between blocks. Keep the two exact
 * doubles live across timer slices, gettid, #UD, #PF and both sigreturns.
 * The non-FP parts are compiled with -mgeneral-regs-only. RDI and RSI retain
 * the tag and job number independently of the current APIC ID. */
/* The 16 XPS CPUs have IDs as high as 70. A register BTS alone would
 * silently alias IDs 0 and 64. Return a SysV RDX:RAX pair, zero on any
 * ID outside this fixture's 128-bit mask. No memory writes in the loop. */
extern mask_t compute(u64 tag, u64 number, u32 blocks, u32 steps);
asm(".pushsection .aploop,\"ax\",@progbits\n"
    "compute: push %rbx; mov %edx,%r9d; mov %ecx,%r10d; xor %r8d,%r8d; xor %r11d,%r11d\n"
    " cvtsi2sdq %rsi,%xmm14; movapd %xmm14,%xmm15\n"
    "1: mov $1,%eax; xor %ecx,%ecx; cpuid; shr $24,%ebx\n"
    " cmp $64,%ebx; jb 4f; cmp $128,%ebx; jae 3f; bts %rbx,%r11; jmp 5f\n"
    "4: bts %rbx,%r8\n"
    "5: mov %r10d,%ecx\n"
    "2: addsd %xmm14,%xmm15; dec %ecx; jnz 2b; dec %r9d; jnz 1b\n"
    " mov %r8,%rax; mov %r11,%rdx; pop %rbx; ret\n"
    "3: xor %eax,%eax; xor %edx,%edx; pop %rbx; ret\n"
    ".popsection\n");

static long sys(long nr, u64 a, u64 b, u64 c, u64 d) {
    register u64 r10 asm("r10") = d;
    asm volatile("syscall" : "+a"(nr) : "D"(a), "S"(b), "d"(c), "r"(r10)
                 : "rcx", "r11", "memory", "cc");
    return nr;
}

static __attribute__((noreturn)) void finish(const char *line, u32 status) {
    u64 n = 0;
    while (line[n]) ++n;
    if (sys(__NR_write, 1, (u64)line, n, 0) != (long)n) status = 1;
    sys(__NR_exit_group, status, 0, 0, 0);
    __builtin_trap();
}
#define CHECK(ok, reason) do { if (!(ok)) finish("ap-threads FAIL " reason "\n", 1); } while (0)

/* MAP_PRIVATE | MAP_ANONYMOUS selects lazy pages, not Form's resident
 * MAP_SHARED path. All clone siblings share this address space. Give each
 * a separate cache line on each untouched page. Allocating or clearing the
 * page twice loses one of the values even if every store appeared to work. */
enum { PAGES = 16 };
static volatile unsigned char *fresh;
static u32 ready[PAGES];

static void reserve(void) {
    register u64 flags asm("r10") = 0x22;
    register u64 fd asm("r8") = -1;
    register u64 off asm("r9") = 0;
    long address = __NR_mmap;
    asm volatile("syscall" : "+a"(address) : "D"(0UL), "S"(PAGES * 4096UL), "d"(3UL),
                 "r"(flags), "r"(fd), "r"(off) : "rcx", "r11", "memory", "cc");
    CHECK(address > 0 && !(address & 4095), "mmap");
    fresh = (volatile unsigned char *)address;
}

static void touch(u64 i) {
    for (int p = 0; p < PAGES; ++p) {
        __atomic_fetch_add(&ready[p], 1, __ATOMIC_ACQ_REL);
        for (u32 n = 1; LOAD(ready[p]) != JOBS; ++n) {
            asm volatile("pause");
            /* Give a serial schedule a chance to reach the barrier too. */
            if (!(n & 131071)) CHECK(!sys(__NR_sched_yield, 0, 0, 0, 0), "yield");
            CHECK(n < (1U << 27), "barrier");
        }
        fresh[p * 4096 + i * 64] = i + p + 1;
    }
}

static u64 tls(void) {
    u64 fs, gs;
    asm volatile("mov %%fs:0,%0; mov %%gs:0,%1" : "=r"(fs), "=r"(gs) : : "memory");
    CHECK(fs - TAG < JOBS && gs == ~fs, "tls");
    return fs - TAG;
}

static u64 bits(u64 value) {
    u64 result;
    asm volatile("cvtsi2sdq %1,%%xmm0; movq %%xmm0,%0" : "=r"(result) : "r"(value));
    return result;
}

static u64 answer(u64 i) { return (i + 1) * (1UL + BLOCKS * STEPS); }

/* Linux x86-64 rt_sigframe: siginfo.si_addr at +16, mcontext at uc+40.
 * Only resume the two specific user instructions above, never a stray fault. */
struct info { u32 sig, err, code, pad; u64 addr; };
struct context { u64 prefix[5], regs[24]; };
static void handler(int sig, struct info *info, struct context *uc) {
    u64 i = tls(), *m = uc->regs;
    if (sig == 11 && info->addr - (u64)fresh < PAGES * 4096) {
        if (info->code == 2 && m[20] == 14 && m[19] == 6 && m[22] == info->addr)
            finish("ap-threads FAIL first touch denied\n", 1);
        finish("ap-threads FAIL unexpected page fault\n", 1);
    }
    u64 *fx = (u64 *)m[23];
    u32 seen = LOAD(jobs[i].delivered);
    CHECK((u32)sig == info->sig && fx && fx[48] == bits(i + 1) &&
          fx[50] == bits(answer(i)), "signal fp");
    if (sig == 4) {
        CHECK(!seen && info->code == 2 && info->addr == (u64)illegal &&
              m[16] == (u64)illegal && m[20] == 6 && m[19] == 0, "ud");
        m[16] = (u64)after_illegal;
    } else {
        u64 addr = HOLE + 4096 * i;
        CHECK(sig == 11 && seen == 1 && info->code == 1 && info->addr == addr &&
              m[16] == (u64)page && m[20] == 14 && m[19] == 4 && m[22] == addr, "pf");
        m[16] = (u64)after_page;
    }
    __atomic_store_n(&jobs[i].delivered, seen + 1, __ATOMIC_RELEASE);
    asm volatile("pxor %%xmm14,%%xmm14; pxor %%xmm15,%%xmm15" ::: "memory");
}

static void exceptions(void) {
    long pid = sys(__NR_fork, 0, 0, 0, 0);
    CHECK(pid >= 0, "fork");
    if (!pid) {
        illegal();
        sys(__NR_exit, 1, 0, 0, 0);
        __builtin_trap();
    }
    int status = -1;
    for (int tries = 0; tries < 128; ++tries) {
        long result = sys(__NR_wait4, pid, (u64)&status, 1, 0); /* WNOHANG */
        if (result == pid) break;
        CHECK(result == 0 && !sys(__NR_sched_yield, 0, 0, 0, 0), "wait");
    }
    CHECK(status == 4, "unhandled ud");
    /* SA_RESTORER | SA_SIGINFO, kernel sigset size 8. */
    const u64 action[] = {(u64)handler, 0x04000004, (u64)restore, 0};
    CHECK(!sys(__NR_rt_sigaction, 4, (u64)action, 0, 8) &&
          !sys(__NR_rt_sigaction, 11, (u64)action, 0, 8), "sigaction");
}

/* Exercise short, migrating jobs as well as the uninterrupted long one.
 * A BSP can otherwise spend most of a long compute interval alone after
 * its peers' shorter local timers expire. Yield between real FP bursts,
 * never inside the tagged loop. Verify the saved result after each switch.
 * Do not credit these CPUID samples toward the final long-run mask. */
static void bursts(u64 i) {
    for (u32 turn = 0; turn < 48; ++turn) {
        /* Stretch the tagged window across multiple timer slices so an
         * observer under load can catch a real BSP+AP pair on sparse IDs. */
        u32 blocks = 96 + (turn + i) % 9;
        mask_t mask = compute(TAG + i, i + 1, blocks, STEPS);
        CHECK(mask, "burst apic");
        CHECK(!sys(__NR_sched_yield, 0, 0, 0, 0), "burst yield");
        u64 sum;
        asm volatile("movq %%xmm15,%0" : "=r"(sum));
        CHECK(sum == bits((i + 1) * (1UL + blocks * STEPS)) && tls() == i, "burst state");
    }
}

static void work(struct job *j) {
    u64 i = j - jobs;
    CHECK(!sys(__NR_arch_prctl, 0x1001, (u64)&j->gs, 0, 0) && tls() == i, "gs");
    touch(i);
    bursts(i);
    mask_t mask = compute(TAG + i, i + 1, BLOCKS, STEPS);
    CHECK(mask, "apic id");
    CHECK(sys(__NR_gettid, 0, 0, 0, 0) == LOAD(j->tid) && tls() == i, "tid");
    illegal();
    page(HOLE + 4096 * i);
    u64 seed, sum;
    asm volatile("movq %%xmm14,%0; movq %%xmm15,%1" : "=r"(seed), "=r"(sum));
    CHECK(seed == bits(i + 1) && sum == bits(answer(i)) &&
          LOAD(j->delivered) == 2 && tls() == i, "return");
    u64 value;
    asm volatile("cvttsd2siq %%xmm15,%0" : "=r"(value));
    __atomic_fetch_add(&total, value, __ATOMIC_RELAXED);
    __atomic_store_n(&j->low, (u64)mask, __ATOMIC_RELEASE);
    __atomic_store_n(&j->high, (u64)(mask >> 64), __ATOMIC_RELEASE);
}

void child(struct job *j) {
    work(j);
    sys(__NR_exit, 0, 0, 0, 0);
    __builtin_trap();
}

static const char digits[] = "0123456789abcdef";
static mask_t requested(const char *text) {
    mask_t mask = 0;
    int i = 0;
    for (; i < 32 && text[i]; ++i) {
        int n = 0;
        while (n < 16 && digits[n] != text[i]) ++n;
        CHECK(n < 16, "mask");
        mask = (mask << 4) | n;
    }
    CHECK(!text[i] && i == (mask > 0xffff ? 32 : 4) && (mask & 1), "mask");
    return mask;
}

static void hex(char *dst, mask_t value, int n) {
    while (n) {
        dst[--n] = digits[value & 15];
        value >>= 4;
    }
}

static mask_t observed(struct job *j) {
    return (mask_t)LOAD(j->high) << 64 | LOAD(j->low);
}

void run(u64 *entry) {
    CHECK(entry[0] == 2, "usage ap-threads mask");
    mask_t wanted = requested((const char *)entry[2]);
    exceptions();
    reserve();
    for (u64 i = 0; i < JOBS; ++i) {
        jobs[i].fs = TAG + i;
        jobs[i].gs = ~(TAG + i);
    }
    jobs[0].tid = sys(__NR_gettid, 0, 0, 0, 0);
    CHECK(jobs[0].tid && !sys(__NR_arch_prctl, 0x1002, (u64)jobs, 0, 0), "fs");
    for (int i = 1; i < JOBS; ++i) {
        CHECK(spawn(&jobs[i], stacks[i - 1] + STACK, &jobs[i].tid) > 0, "clone");
    }
    /* Form times().tms_utime advances on a BSP CPL3 timer sample only. */
    u64 before[4], after[4];
    CHECK(sys(__NR_times, (u64)before, 0, 0, 0) >= 0, "times");
    work(jobs);
    CHECK(sys(__NR_times, (u64)after, 0, 0, 0) >= 0 && after[0] > before[0], "tick");
    int left = 512;
    mask_t seen = observed(jobs);
    for (int i = 1; i < JOBS; ++i) {
        while (LOAD(jobs[i].tid)) {
            CHECK(left-- > 0 && !sys(__NR_sched_yield, 0, 0, 0, 0), "join");
        }
        mask_t mask = observed(&jobs[i]);
        CHECK(mask, "worker");
        seen |= mask;
    }
    for (int p = 0; p < PAGES; ++p) {
        for (int i = 0; i < JOBS; ++i)
            CHECK(fresh[p * 4096 + i * 64] == i + p + 1, "shared page");
        CHECK(!fresh[p * 4096 + 4095], "zero fill");
    }
    u64 sum = LOAD(total);
    CHECK(sum == answer(0) * JOBS * (JOBS + 1) / 2, "sum");
    /* Keep each report line shorter than the 80-column console. */
    char line[112];
    char *p = line;
    const char *s = seen == wanted ? "ap-threads ok apic=" : "ap-threads FAIL apic=";
    while (*s) *p++ = *s++;
    int width = seen > 0xffff ? 32 : 4;
    hex(p, seen, width);
    p += width;
    if (seen == wanted) {
        for (s = " sum="; *s;) *p++ = *s++;
        hex(p, sum, 16);
        p += 16;
        *p++ = width == 32 ? '\n' : ' ';
        for (s = "tls fp trap tick pages"; *s;) *p++ = *s++;
    }
    *p++ = '\n';
    *p = 0;
    finish(line, seen != wanted);
}
