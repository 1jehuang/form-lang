"""APIC identity coverage, not a cycle, speed or throughput bound."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

PROBE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <errno.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { dprintf(2,"manycpu line %d errno %d\n",__LINE__,errno); _exit(1); } } while (0)
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "shared counters");
static unsigned count, guest, full;
static atomic_uint ready, seen, completed, first_missing;
static _Thread_local volatile long cookie;

static void affinity(void) {
    if (!guest) return; // Native Linux allows subsets and sparse cpusets.
    unsigned long mask = 0;
    CHECK(syscall(SYS_sched_getaffinity, 0, sizeof mask, &mask) == 8 && mask == full);
    CHECK(syscall(SYS_sched_setaffinity, 0, sizeof mask, &mask) == 0);
    mask = 0;
    CHECK(syscall(SYS_sched_setaffinity, 0, sizeof mask, &mask) == -1 && errno == EINVAL);
    if (count > 1) {
        mask = full >> 1;
        CHECK(syscall(SYS_sched_setaffinity, 0, sizeof mask, &mask) == -1 && errno == EOPNOTSUPP);
        mask = 1UL << (count - 1);
        CHECK(syscall(SYS_sched_setaffinity, 0, sizeof mask, &mask) == -1 && errno == EOPNOTSUPP);
    }
    mask = 0;
    CHECK(syscall(SYS_sched_getaffinity, 0, sizeof mask, &mask) == 8 && mask == full);
}

static void sample(void) {
    unsigned a,b,c,d;
    __cpuid(1,a,b,c,d);
    if (!guest) return;
    unsigned id = b >> 24;
    CHECK(id < count);
    if (count > 1) CHECK(((b >> 16) & 255) == count && (d & (1u << 28)));
    atomic_fetch_or(&seen, 1u << id);
}

// Live x87 and SIMD values across a hot loop and a scheduling boundary.
static void compute(long value) {
    long scalar, vector, rc;
    __asm__ volatile(
        "fildq %[in]; movq %[in],%%xmm14; punpcklqdq %%xmm14,%%xmm14;"
        "pxor %%xmm15,%%xmm15; mov $32768,%%ecx;"
        "1: paddq %%xmm14,%%xmm15; dec %%ecx; jnz 1b;"
        "syscall; fadd %%st(0),%%st(0); fistpq %[scalar];"
        "psrldq $8,%%xmm15; movq %%xmm15,%[vector]"
        : [scalar] "=m"(scalar), [vector] "=r"(vector), "=a"(rc)
        : [in] "m"(value), "2"((long)SYS_sched_yield)
        : "rcx", "r11", "xmm14", "xmm15", "st", "memory", "cc");
    CHECK(rc == 0 && scalar == value * 2 && vector == value * 32768);
}

static void *worker(void *arg) {
    uintptr_t id = (uintptr_t)arg;
    cookie = 10000 + id * 100;
    atomic_fetch_add(&ready, 1);
    // All count+1 tasks runnable before sampling, even at maximum fanout.
    while (atomic_load(&ready) != count + 1) __asm__ volatile("pause");
    unsigned long sum = 0;
    for (unsigned i = 0; i < 24; ++i) {
        sample();
        compute(cookie + i);
        sample();
        sum += cookie + i;
    }
    // Keep the runnable set hot if the original work finished before a
    // peer was scheduled. Sample between fixed user-space slices, not just
    // after yields. Native selftest exercises the entire bounded tail.
    unsigned missing = full & ~atomic_load(&seen);
    if (guest && missing) {
        unsigned unset = 0;
        atomic_compare_exchange_strong(&first_missing, &unset, missing);
    }
    for (unsigned round = 0; round < 128 && (!guest || atomic_load(&seen) != full); ++round) {
        for (unsigned slice = 0; slice < 4; ++slice) {
            for (unsigned j = 0; j < 131072; ++j) __asm__ volatile("" ::: "memory");
            sample();
        }
        compute(cookie + round);
        sample();
        CHECK(cookie == (long)(10000 + id * 100));
    }
    CHECK(!(atomic_fetch_or(&completed, 1u << id) & (1u << id)));
    return (void *)sum;
}

static void verify(unsigned id, void *result) {
    CHECK((uintptr_t)result == 24 * (10000 + 100 * id) + 23 * 12);
}

int main(int argc, char **argv) {
    CHECK(argc == 3);
    count = atoi(argv[1]);
    guest = atoi(argv[2]);
    CHECK(count >= 1 && count <= 16);
    full = (1u << count) - 1;
    affinity();
    pthread_attr_t attr;
    pthread_t threads[16];
    CHECK(!pthread_attr_init(&attr));
    CHECK(!pthread_attr_setstacksize(&attr, 256 * 1024));
    for (uintptr_t i = 0; i < count; ++i)
        CHECK(!pthread_create(&threads[i], &attr, worker, (void *)i));
    CHECK(!pthread_attr_destroy(&attr));
    verify(count, worker((void *)(uintptr_t)count));
    for (unsigned i = 0; i < count; ++i) {
        void *result;
        CHECK(!pthread_join(threads[i], &result));
        verify(i, result);
    }
    CHECK(completed == (1u << (count + 1)) - 1);
    if (guest) {
        unsigned mask = atomic_load(&seen);
        if (mask != full)
            dprintf(2, "manycpu %u first missing %x final missing %x seen %x expected %x\n",
                    count, atomic_load(&first_missing), full & ~mask, mask, full);
        CHECK(seen == full); // Includes APIC 15 at the upper boundary.
    }

    // Separate address spaces inherit, then overwrite, the leader's TLS.
    pid_t children[2];
    for (int i = 0; i < 2; ++i) {
        children[i] = fork();
        CHECK(children[i] >= 0);
        if (!children[i]) {
            CHECK(cookie == 10000 + 100 * count);
            cookie = 71 + i;
            affinity();
            for (int j = 0; j < 8; ++j) { sample(); compute(cookie + j); }
            _exit(cookie);
        }
    }
    for (int i = 0; i < 2; ++i) {
        int status;
        CHECK(waitpid(children[i], &status, 0) == children[i]);
        CHECK(WIFEXITED(status) && WEXITSTATUS(status) == 71 + i);
    }
    CHECK(cookie == 10000 + 100 * count);
    printf("manycpu %u mask %x\n", count, atomic_load(&seen));
    return 0;
}
'''


def run(root, command, expected, code=0, error=b''):
    result = subprocess.run(command, cwd=root, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=35, env={'PATH': '/usr/bin:/bin'})
    if (result.returncode, result.stdout, result.stderr) != (code, expected, error):
        raise RuntimeError(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--kernel', type=Path)
    mode.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    if args.kernel and not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        binary = root / 'manycpu'
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-pthread', '-Wall', '-Wextra',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), cwd=root,
                       check=True, timeout=30, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)})
        binding = ['--elf', '/manycpu', binary, '--', '/manycpu']
        for count in (1, 2, 3, 8, 16):
            if args.selftest:
                run(root, [binary, str(count), '0'], f'manycpu {count} mask 0\n'.encode())
            else:
                run(root, [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '25000',
                           '--cpus', str(count), *binding, str(count), '1'],
                    f'manycpu {count} mask {(1 << count) - 1:x}\n'.encode())
        if not args.selftest:
            for backend, count in [('--kvm', 0), ('--kvm', 17), ('--tcg', 2), ('--pair', 16)]:
                run(root, [args.kernel, backend, '--cpus', str(count), *binding, '1', '1'], b'', 1,
                    b'form-kernel: invalid arguments or bindings (see --help)\n')


if __name__ == '__main__':
    main()
