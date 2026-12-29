"""Optional KVM sample at the 256-task ceiling, not a scheduler proof.

Under first-free allocation, the leader plus 254 retained siblings force
worker 255 into the last slot. CPUID witnesses peer execution, not a slot
number, fairness or speed. One refused create does not identify its cause.
"""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile


PROBE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <errno.h>
#include <limits.h>
#include <linux/futex.h>
#include <pthread.h>
#include <sched.h>
#include <stdatomic.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

_Static_assert(ATOMIC_INT_LOCK_FREE == 2 && sizeof(atomic_int) == 4, "futex word");
enum { LAST = 255, SAMPLES = 512 };
static atomic_int ready, sample_gate, sampled, release_gate;
static pthread_t threads[LAST + 1];

static void await(atomic_int *gate) {
    while (!atomic_load(gate)) {
        long rc = syscall(SYS_futex, gate, FUTEX_WAIT_PRIVATE, 0, NULL, NULL, 0);
        if (rc < 0 && errno != EAGAIN && errno != EINTR) _exit(2);
    }
}

static void open_gate(atomic_int *gate) {
    atomic_store(gate, 1);
    if (syscall(SYS_futex, gate, FUTEX_WAKE_PRIVATE, INT_MAX, NULL, NULL, 0) < 0)
        _exit(2);
}

static int observed_peer(void) {
    for (unsigned n = 0; n < SAMPLES; ++n) {
        unsigned a, b, c, d;
        __cpuid(1, a, b, c, d);
        if (b >> 24) return (b >> 24) < 3;
        for (unsigned j = 0; j < 131072; ++j) __asm__ volatile("" ::: "memory");
        if ((n & 3) == 3 && sched_yield()) return 0;
    }
    return 0;
}

static void *worker(void *arg) {
    uintptr_t id = (uintptr_t)arg;
    atomic_fetch_add(&ready, 1);
    if (id == LAST) {
        await(&sample_gate);
        int peer = observed_peer();
        atomic_store(&sampled, 1);
        if (!peer) return NULL;
    } else {
        await(&release_gate);
    }
    return arg;
}

static int joined(unsigned id) {
    void *value;
    return !pthread_join(threads[id - 1], &value) && (uintptr_t)value == id;
}

int main(void) {
    pthread_attr_t attr;
    if (pthread_attr_init(&attr)) return 1;
    unsigned created = 0;
    int ok = !pthread_attr_setstacksize(&attr, 128 * 1024);
    while (ok && created < LAST) {
        uintptr_t id = created + 1;
        if (pthread_create(&threads[created], &attr, worker, (void *)id)) ok = 0;
        else ++created;
    }
    if (ok) {
        // No worker can exit before this attempt. Keep the leader runnable
        // during sampling rather than blocking it on the last worker's join.
        while (atomic_load(&ready) != LAST)
            if (sched_yield()) { ok = 0; break; }
        if (ok && !pthread_create(&threads[LAST], &attr, worker, (void *)(uintptr_t)(LAST + 1))) {
            ++created;
            ok = 0;
        }
    }
    if (pthread_attr_destroy(&attr)) ok = 0;
    open_gate(&sample_gate);
    if (created >= LAST) {
        // Yielding here instead puts the only other runnable task back
        // on the bootstrap CPU. Give it a peer window, bounded by --wall-ms.
        while (!atomic_load(&sampled))
            __asm__ volatile("pause" ::: "memory");
        if (!joined(LAST)) ok = 0;
    }
    open_gate(&release_gate);
    for (unsigned id = 1; id <= created; ++id)
        if (id != LAST && !joined(id)) ok = 0;
    if (!ok || atomic_load(&ready) != LAST) return 1;
    puts("peer ceiling ok");
    return 0;
}
'''


def run(kernel: Path):
    if not kernel.is_absolute():
        raise ValueError('--kernel must be absolute')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp).resolve()
        binary = root / 'peer-ceiling'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        subprocess.run(['/usr/bin/cc', '-std=c11', '-O2', '-static', '-no-pie', '-pthread',
                        '-Wall', '-Wextra', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=root, env=env, timeout=30, check=True)
        result = subprocess.run([kernel, '--kvm', '--memory', '512', '--wall-ms', '60000',
                                 '--tasks', '256', '--cpus', '3', '--elf', '/peer-ceiling', binary,
                                 '--', '/peer-ceiling'], cwd=root, env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=75)
        if (result.returncode, result.stdout, result.stderr) != (0, b'peer ceiling ok\n', b''):
            raise RuntimeError(result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--kernel', type=Path, required=True)
    args = parser.parse_args()
    if not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    run(args.kernel)
