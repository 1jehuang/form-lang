"""Linux pthread oracle and admitted KVM scheduler controls."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <cpuid.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <linux/futex.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) _exit(__LINE__); } while (0)
_Static_assert(ATOMIC_INT_LOCK_FREE == 2, "lock-free rendezvous");
static _Atomic int turn, reply, ack, phase;
static int cpus;
static _Thread_local volatile int cookie;
static _Thread_local volatile sig_atomic_t hits;
static void caught(int sig) { hits += sig == SIGUSR1; }
static int cpu(void) {
    unsigned a,b,c,d;
    __cpuid(1,a,b,c,d);
    if (cpus) CHECK((b >> 24) < cpus);
    if (cpus > 1) CHECK((d & (1u<<28)) && ((b>>16)&255)==(unsigned)cpus);
    return b >> 24;
}
static void exchange(int id) {
    // Sandwich a peer sample between local samples. Match by sequence.
    int seen = 0;
    for (int i=1; i<=(cpus==1 ? 8 : 128); ++i) {
        if (!id) {
            int before = cpu();
            turn = i;
            while (ack != i) __asm__ volatile("pause");
            int after = cpu();
            seen |= before == after && before != reply;
        } else {
            while (turn != i) __asm__ volatile("pause");
            reply = cpu();
            ack = i;
        }
    }
    if (!id && cpus) CHECK(seen == (cpus > 1));
}
static void *run(void *arg) {
    long id = (long)arg;
    cookie = 99 + id;
    if (cpus) {
        cpu_set_t mask;
        CHECK(!sched_getaffinity(0,sizeof mask,&mask));
        CHECK(CPU_COUNT(&mask)==cpus && CPU_ISSET(0,&mask));
        for (int i=1; i<cpus; ++i) CHECK(CPU_ISSET(i,&mask));
    }
    exchange(id);
    for (int i=0;i<12;i++) {
        volatile char *p = mmap(NULL,65536,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        CHECK(p != MAP_FAILED);
        for (int j=0;j<16;j++) p[j*4096]=cookie+j;
        long value = cookie * 100 + i, out, rc;
        // Keep vector state live across a scheduling syscall.
        __asm__ volatile("movq %2,%%xmm14; punpcklqdq %%xmm14,%%xmm14; syscall; "
                         "paddq %%xmm14,%%xmm14; psrldq $8,%%xmm14; movq %%xmm14,%0"
                         : "=r"(out), "=a"(rc) : "r"(value), "1"((long)SYS_sched_yield)
                         : "rcx","r11","xmm14","memory","cc");
        CHECK(!rc && out==2*value && cookie==99+id);
        CHECK(!raise(SIGUSR1) && hits==i+1);
        for (int j=0;j<16;j++) CHECK(p[j*4096]==cookie+j);
        CHECK(!munmap((void*)p,65536));
        int want=2*i+id;
        while (phase != want) syscall(SYS_futex,&phase,FUTEX_WAIT_PRIVATE,want-1,NULL,0,0);
        phase=want+1;
        CHECK(syscall(SYS_futex,&phase,FUTEX_WAKE_PRIVATE,1,NULL,0,0)>=0);
    }
    return NULL;
}
int main(int argc,char **argv) {
    CHECK(argc==2 || argc==3);
    cpus=atoi(argv[1]);
    if (cpus) {
        struct rlimit limit;
        unsigned long tasks = argc == 3 ? atoi(argv[2]) : 64;
        CHECK(!getrlimit(RLIMIT_NPROC,&limit));
        CHECK(limit.rlim_cur==tasks && limit.rlim_max==tasks);
    }
    CHECK(signal(SIGUSR1,caught)!=SIG_ERR);
    pthread_t t;
    CHECK(!pthread_create(&t,NULL,run,(void*)1));
    run(NULL);
    CHECK(!pthread_join(t,NULL) && phase==24);
    for(int i=0;i<4;i++) {
        int status;
        pid_t child=fork();
        CHECK(child>=0);
        if (!child) { cookie=17+i; _exit(cookie); }
        CHECK(waitpid(child,&status,0)==child && WIFEXITED(status));
        CHECK(WEXITSTATUS(status)==17+i && cookie==99);
    }
    puts("parallel ok");
}
'''


class Parallel(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.binary = Path(tmp.name) / 'parallel'
        subprocess.run(['cc', '-O2', '-pthread', '-x', 'c', '-', '-o', cls.binary],
                       input=PROBE.encode(), check=True, timeout=30)

    def execute(self, *args):
        return subprocess.run(args, cwd=self.binary.parent, stdin=subprocess.DEVNULL,
                              capture_output=True, timeout=30)

    def test_native(self):
        result = self.execute(self.binary, '0')
        self.assertEqual((result.returncode, result.stdout), (0, b'parallel ok\n'), result.stderr)

    def guest(self, count, *options, tasks=None):
        extra = [str(tasks)] if tasks else []
        result = self.execute(KERNEL, '--kvm', '--report', '--memory', '256', *options,
                              '--elf', '/parallel', self.binary, '--', '/parallel', str(count), *extra)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\nparallel ok\n\nForm Kernel: exit 0x0 \n'),
                         result.stderr)

    def test_default(self):
        self.guest(1)

    def test_explicit(self):
        # Exercise the first count above the former 16-CPU limit as well.
        for count in (1, 2, 17):
            with self.subTest(count=count):
                self.guest(count, '--cpus', str(count))

    def test_shared_policy(self):
        with tempfile.TemporaryDirectory(dir=self.binary.parent) as directory:
            self.guest(2, '--tasks', '3', '--cpus', '2', '--volume', directory,
                       '--allow-tcp', '127.0.0.2:32001', tasks=3)
            self.assertTrue((Path(directory) / 'form.volume').is_file())

    def test_refused(self):
        for backend, count in [('--kvm', '0'), ('--kvm', '97'), ('--kvm', 'x'), ('--tcg', '2')]:
            with self.subTest(backend=backend, count=count):
                result = self.execute(KERNEL, backend, '--cpus', count, '--elf', '/parallel',
                                      self.binary, '--', '/parallel', '0')
                self.assertEqual(result.returncode, 1)
                self.assertIn(b'invalid arguments or bindings', result.stderr)
                self.assertNotIn(b'parallel ok', result.stdout)


if __name__ == '__main__':
    unittest.main()
