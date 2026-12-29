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
_Static_assert(sizeof(unsigned long) == 8 && ATOMIC_LONG_LOCK_FREE == 2, "x86-64 bitmap words");
enum { MAX_CPUS = 96 };
static unsigned count, guest, leaf1_ecx, extended_ecx;
static unsigned long full[2], first_missing[2];
static atomic_uint ready;
static atomic_ulong seen[2], completed[2];
static atomic_flag recorded = ATOMIC_FLAG_INIT;
static _Thread_local volatile long cookie;

// Both APIC ids and task ids (including the leader at count) fit two words.
static unsigned long word(unsigned bits, unsigned index) {
    unsigned start = 64 * index;
    if (bits <= start) return 0;
    if (bits >= start + 64) return ~0UL;
    return (1UL << (bits - start)) - 1;
}

static int covered(void) {
    return atomic_load(&seen[0]) == full[0] && atomic_load(&seen[1]) == full[1];
}

static void affinity(void) {
    if (!guest) return; // Native Linux allows subsets and sparse cpusets.
    unsigned long mask[2] = {0, 0};
    long size = count <= 64 ? 8 : 16;
    CHECK(syscall(SYS_sched_getaffinity, 0, size - 1, mask) == -1 && errno == EINVAL);
    if (count > 64)
        CHECK(syscall(SYS_sched_getaffinity, 0, 8, mask) == -1 && errno == EINVAL);
    CHECK(syscall(SYS_sched_getaffinity, 0, size, mask) == size);
    CHECK(mask[0] == full[0] && mask[1] == full[1]);
    CHECK(syscall(SYS_sched_setaffinity, 0, size, mask) == 0);

    // platformPin counts bytes, not whole words. Missing bytes are zero
    // even when the backing buffer still contains every online bit.
    long needed = (count + 7) / 8;
    CHECK(syscall(SYS_sched_setaffinity, 0, 0L, mask) == -1 && errno == EINVAL);
    CHECK(syscall(SYS_sched_setaffinity, 0, needed, mask) == 0);
    if (needed > 1) {
        CHECK(syscall(SYS_sched_setaffinity, 0, needed - 1, mask) == -1 && errno == EOPNOTSUPP);
        unsigned long omitted[2] = {0, 0};
        omitted[(count - 1) / 64] = 1UL << ((count - 1) % 64);
        CHECK(syscall(SYS_sched_setaffinity, 0, needed - 1, omitted) == -1 && errno == EINVAL);
    }
    // Thirteen bytes cover all 96 possible CPUs plus offline bits.
    // Offline bits neither disqualify a full mask nor rescue an empty one.
    unsigned long padded[3] = {~0UL, ~0UL, ~0UL};
    CHECK(syscall(SYS_sched_setaffinity, 0, 13L, padded) == 0);
    // The byte walk also accepts an unaligned starting address.
    CHECK(syscall(SYS_sched_setaffinity, 0, 13L, (unsigned char *)padded + 1) == 0);
    CHECK(syscall(SYS_sched_setaffinity, 0, sizeof padded, padded) == 0);
    padded[0] = ~full[0];
    padded[1] = ~full[1];
    CHECK(syscall(SYS_sched_setaffinity, 0, 13L, padded) == -1 && errno == EINVAL);
    if (count > 1) {
        padded[0] |= 1UL;
        CHECK(syscall(SYS_sched_setaffinity, 0, 13L, padded) == -1 && errno == EOPNOTSUPP);
    }
    mask[0] = mask[1] = 0;
    CHECK(syscall(SYS_sched_setaffinity, 0, size, mask) == -1 && errno == EINVAL);
    if (count > 1) {
        mask[0] = word(count - 1, 0);
        mask[1] = word(count - 1, 1);
        CHECK(syscall(SYS_sched_setaffinity, 0, size, mask) == -1 && errno == EOPNOTSUPP);
        mask[0] = mask[1] = 0;
        mask[(count - 1) / 64] = 1UL << ((count - 1) % 64);
        CHECK(syscall(SYS_sched_setaffinity, 0, size, mask) == -1 && errno == EOPNOTSUPP);
    }
    mask[0] = mask[1] = 0;
    CHECK(syscall(SYS_sched_getaffinity, 0, sizeof mask, mask) == size);
    CHECK(mask[0] == full[0] && mask[1] == full[1]);

    // Oversized gets write only the returned 8 or 16 bytes.
    const unsigned long sentinel = 0xa55aa55aa55aa55aUL;
    padded[0] = padded[1] = padded[2] = sentinel;
    CHECK(syscall(SYS_sched_getaffinity, 0, sizeof padded, padded) == size);
    CHECK(padded[0] == full[0]);
    CHECK(padded[1] == (size == 8 ? sentinel : full[1]));
    CHECK(padded[2] == sentinel);
}

static void sample(void) {
    unsigned a,b,c,d;
    __cpuid(1,a,b,c,d);
    if (!guest) return;
    unsigned id = b >> 24;
    CHECK(id < count);
    if (count > 1) CHECK(((b >> 16) & 255) == count && (d & (1u << 28)));
    // Check each sampled virtual CPU against the original boot CPU. The
    // single-core probe also compares these values to the KVM input table.
    CHECK(c == leaf1_ecx);
    unsigned x, y, z;
    __cpuid(0x80000001, x, y, c, z);
    CHECK(c == extended_ecx);
    if (guest == 2) {
        // Vcpu.form leaves the scalar logical-count field and HTT clear.
        if (count == 1) CHECK(!((b >> 16) & 255) && !(d & (1u << 28)));
        return; // No shared bitmap or worker synchronization in ABI mode.
    }
    unsigned long bit = 1UL << (id % 64);
    // No repeated locked writes to the same cache line once observed.
    if (!(atomic_load(&seen[id / 64]) & bit)) atomic_fetch_or(&seen[id / 64], bit);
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
    // Retain the noncooperative barrier at the original 1..16 widths.
    // Beyond that, yield while the parent is still creating workers:
    // a spin on oversubscribed hosts can starve the parent indefinitely.
    while (atomic_load(&ready) != count + 1) {
        if (count <= 16) __asm__ volatile("pause");
        else CHECK(sched_yield() == 0);
    }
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
    if (guest && !covered() && !atomic_flag_test_and_set(&recorded)) {
        for (unsigned w = 0; w < 2; ++w) first_missing[w] = full[w] & ~atomic_load(&seen[w]);
    }
    for (unsigned round = 0; round < 128 && (!guest || !covered()); ++round) {
        for (unsigned slice = 0; slice < 4; ++slice) {
            for (unsigned j = 0; j < 131072; ++j) __asm__ volatile("" ::: "memory");
            sample();
        }
        compute(cookie + round);
        sample();
        CHECK(cookie == (long)(10000 + id * 100));
    }
    unsigned long bit = 1UL << (id % 64);
    CHECK(!(atomic_fetch_or(&completed[id / 64], bit) & bit));
    return (void *)sum;
}

static void verify(unsigned id, void *result) {
    CHECK((uintptr_t)result == 24 * (10000 + 100 * id) + 23 * 12);
}

int main(int argc, char **argv) {
    CHECK(argc == 3);
    count = atoi(argv[1]);
    guest = atoi(argv[2]);
    CHECK(count >= 1 && count <= MAX_CPUS);
    for (unsigned w = 0; w < 2; ++w) full[w] = word(count, w);
    affinity();
    if (guest) {
        unsigned a, b, d;
        __cpuid(1, a, b, leaf1_ecx, d);
        __cpuid(0x80000001, a, b, extended_ecx, d);
        CHECK((leaf1_ecx & bit_RDRND) && !(leaf1_ecx & ~0x40982201u));
        CHECK(!(extended_ecx & ~1u));
    }
    if (guest == 2) {
        sample();
        printf("manycpu %u abi ok\n", count);
        return 0;
    }
    pthread_attr_t attr;
    pthread_t threads[MAX_CPUS];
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
    for (unsigned w = 0; w < 2; ++w) {
        CHECK(atomic_load(&completed[w]) == word(count + 1, w));
        unsigned long mask = atomic_load(&seen[w]);
        if (guest && mask != full[w])
            dprintf(2, "manycpu %u word %u first missing %lx final missing %lx seen %lx expected %lx\n",
                    count, w, first_missing[w], full[w] & ~mask, mask, full[w]);
        CHECK(mask == (guest ? full[w] : 0));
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
    unsigned long lo = atomic_load(&seen[0]), hi = atomic_load(&seen[1]);
    if (hi) printf("manycpu %u mask %lx%016lx\n", count, hi, lo);
    else printf("manycpu %u mask %lx\n", count, lo);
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
    parser.add_argument('--abi-only', action='store_true',
                        help='guest affinity and CPUID only, without worker coverage')
    args = parser.parse_args()
    if args.abi_only and not args.kernel:
        parser.error('--abi-only requires --kernel')
    if args.kernel and not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        binary = root / 'manycpu'
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-pthread', '-Wall', '-Wextra',
                        '-x', 'c', '-', '-o', binary], input=PROBE.encode(), cwd=root,
                       check=True, timeout=30, env={'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)})
        binding = ['--elf', '/manycpu', binary, '--', '/manycpu']
        for count in (1, 2, 3, 8, 16, 32, 63, 64, 65, 96):
            if args.selftest:
                run(root, [binary, str(count), '0'], f'manycpu {count} mask 0\n'.encode())
            elif args.abi_only:
                print(f'manycpu ABI: {count} CPUs', flush=True)
                run(root, [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '25000',
                           '--cpus', str(count), *binding, str(count), '2'],
                    f'manycpu {count} abi ok\n'.encode())
            else:
                # The launcher defaults to 64 tasks. There are count workers
                # plus their leader, and the forks happen only after join.
                print(f'manycpu workers: {count} CPUs', flush=True)
                run(root, [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '25000',
                           '--tasks', str(max(64, count + 1)),
                           '--cpus', str(count), *binding, str(count), '1'],
                    f'manycpu {count} mask {(1 << count) - 1:x}\n'.encode())
        if not args.selftest:
            for backend, count in [('--kvm', 0), ('--kvm', 97), ('--tcg', 2), ('--pair', 16)]:
                run(root, [args.kernel, backend, '--cpus', str(count), *binding, '1', '1'], b'', 1,
                    b'form-kernel: invalid arguments or bindings (see --help)\n')


if __name__ == '__main__':
    main()
