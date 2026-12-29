"""Observe a persistent high-slot worker on a peer after each low-slot reuse.

Slot identity follows from first-free allocation and the three-task cap, not
from APIC numbering. This samples guest dispatch, not an invariant over all
schedules, a particular peer assignment, simultaneous execution or speedup.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


PROBE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) _exit(1); } while (0)
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "shared barriers");
enum { REUSES = 6, HIGH = 9001, ROOT = 9002 };
static atomic_uint ready, sampled, release_low;
static _Thread_local volatile unsigned cookie;

static void wait_for(atomic_uint *phase, unsigned expected) {
    // No timing-based handoff. The launcher bounds a stalled barrier.
    while (atomic_load(phase) != expected)
        __asm__ volatile("pause" ::: "memory");
}

static void *low(void *arg) {
    unsigned round = (uintptr_t)arg;
    CHECK(cookie == 0);
    CHECK(atomic_load(&release_low) == round - 1);
    cookie = round;
    atomic_store(&ready, round);
    wait_for(&release_low, round);
    CHECK(cookie == round);
    return (void *)(uintptr_t)cookie;
}

static void *high(void *arg) {
    CHECK(!arg && cookie == 0);
    cookie = HIGH;
    // The first low worker cannot leave until this worker has started.
    atomic_store(&sampled, 1);
    for (unsigned round = 2; round <= REUSES + 1; ++round) {
        wait_for(&ready, round);
        CHECK(atomic_load(&release_low) == round - 1);
        unsigned peer = 0;
        for (unsigned attempt = 0; attempt < 128 && !peer; ++attempt) {
            for (unsigned slice = 0; slice < 4 && !peer; ++slice) {
                unsigned a, b, c, d;
                __cpuid(1, a, b, c, d);
                peer = b >> 24;
                CHECK(peer < 3);
                if (!peer)
                    for (unsigned j = 0; j < 131072; ++j)
                        __asm__ volatile("" ::: "memory");
            }
            if (!peer) CHECK(sched_yield() == 0);
        }
        CHECK(peer && cookie == HIGH);
        atomic_store(&sampled, round);
    }
    return (void *)(uintptr_t)cookie;
}

static void join_checked(pthread_t thread, unsigned expected) {
    void *result;
    CHECK(!pthread_join(thread, &result));
    CHECK((uintptr_t)result == expected && cookie == ROOT);
}

int main(void) {
    pthread_t persistent, transient;
    pthread_attr_t attr;
    CHECK(!pthread_attr_init(&attr));
    CHECK(!pthread_attr_setstacksize(&attr, 256 * 1024));
    cookie = ROOT;
    for (unsigned round = 1; round <= REUSES + 1; ++round) {
        CHECK(atomic_load(&ready) == round - 1 && atomic_load(&sampled) == round - 1);
        CHECK(!pthread_create(&transient, &attr, low, (void *)(uintptr_t)round));
        wait_for(&ready, round);
        if (round == 1) CHECK(!pthread_create(&persistent, &attr, high, NULL));
        wait_for(&sampled, round);
        atomic_store(&release_low, round);
        join_checked(transient, round);
    }
    join_checked(persistent, HIGH);
    CHECK(!pthread_attr_destroy(&attr));
    puts("peer peak reuse ok");
    return 0;
}
'''


def run(kernel: Path):
    """Compile and check one guest boot, callable separately from the CLI."""
    if not kernel.is_absolute():
        raise ValueError('--kernel must be absolute')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        binary = root / 'peer-peak'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        subprocess.run(['/usr/bin/cc', '-std=c11', '-static', '-no-pie', '-O2', '-pthread',
                        '-Wall', '-Wextra', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=root, check=True, timeout=30, env=env)
        result = subprocess.run([kernel, '--kvm', '--memory', '256', '--wall-ms', '25000',
                                 '--tasks', '3', '--cpus', '3', '--elf', '/peer-peak', binary,
                                 '--', '/peer-peak'], cwd=root, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=35, env=env)
        if (result.returncode, result.stdout, result.stderr) != (0, b'peer peak reuse ok\n', b''):
            raise RuntimeError(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--kernel', type=Path, required=True)
    args = parser.parse_args()
    if not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    run(args.kernel)


if __name__ == '__main__':
    main()
