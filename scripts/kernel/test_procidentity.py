"""Leader identity snapshots and coordinated v2 flow corruptions."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <pthread.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
static int snapshot(const char *path, char *buf, int size) {
    int fd = open(path, O_RDONLY);
    CHECK(fd >= 0);
    int n = 0;
    for (;;) {
        CHECK(n + 113 < size);
        int r = read(fd, buf+n, 113);
        CHECK(r >= 0);
        if (!r) break;
        n += r;
    }
    buf[n] = 0;
    CHECK(!close(fd));
    return 0;
}
static int inspect(const char *name, const char *escaped, int threads) {
    char buf[8192], line[256];
    CHECK(!snapshot("/proc/self/comm", buf, sizeof buf));
    snprintf(line, sizeof line, "%s\n", name);
    CHECK(!strcmp(line, buf));
    CHECK(!snapshot("/proc/self/status", buf, sizeof buf));
    snprintf(line, sizeof line, "Name:\t%s\n", escaped);
    CHECK(!strncmp(buf, line, strlen(line)));
    CHECK(strstr(buf, "\nState:\tR (running)\n") ||
          (threads > 1 && strstr(buf, "\nState:\tS (sleeping)\n")));
#define ROW(k,f,...) do { snprintf(line,sizeof line,"\n" k ":\t" f "\n",__VA_ARGS__); CHECK(strstr(buf,line)); } while (0)
    ROW("Pid", "%d", getpid());
    ROW("Tgid", "%d", getpid());
    ROW("PPid", "%d", getppid());
    ROW("Uid", "%u\t%u\t%u\t%u", getuid(), geteuid(), geteuid(), geteuid());
    ROW("Gid", "%u\t%u\t%u\t%u", getgid(), getegid(), getegid(), getegid());
    ROW("NSpgid", "%d", getpgrp());
    ROW("NSsid", "%d", getsid(0));
    ROW("Threads", "%d", threads);
    ROW("SigBlk", "%016llx", 1ULL << (SIGUSR1-1));
    ROW("SigPnd", "%016llx", 0ULL);
    return 0;
}
/* pthread_create may temporarily block every signal in the caller.
   Read the leader only after its normal mask has been restored. */
static pthread_mutex_t ready = PTHREAD_MUTEX_INITIALIZER;
static void *worker(void *unused) {
    if (pthread_mutex_lock(&ready) || pthread_mutex_unlock(&ready)) return (void *)1;
    /* A per-caller snapshot would now give the wrong SigBlk row. */
    sigset_t empty;
    sigemptyset(&empty);
    if (pthread_sigmask(SIG_SETMASK, &empty, NULL)) return (void *)1;
    if (prctl(PR_SET_NAME, "other") || inspect("parent", "parent", 2)) return (void *)1;
    return NULL;
}
int main(int argc, char **argv) {
    sigset_t mask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGUSR1);
    CHECK(!sigprocmask(SIG_SETMASK, &mask, NULL));
    CHECK(!inspect("identity", "identity", 1));
    if (argc == 2) return 0;
    CHECK(!prctl(PR_SET_NAME, "a\\b\nc"));
    CHECK(!inspect("a\\b\nc", "a\\\\b\\nc", 1));
    CHECK(!prctl(PR_SET_NAME, "123456789abcdef-long"));
    CHECK(!inspect("123456789abcdef", "123456789abcdef", 1));
    CHECK(!prctl(PR_SET_NAME, "parent"));
    int child = fork();
    CHECK(child >= 0);
    if (!child) {
        CHECK(setsid() == getpid());
        CHECK(!inspect("parent", "parent", 1));
        execl(argv[0], argv[0], "again", (char *)NULL);
        _exit(99);
    }
    int status;
    CHECK(waitpid(child, &status, 0) == child && !status);
    pthread_t t;
    void *result;
    CHECK(!pthread_mutex_lock(&ready));
    CHECK(!pthread_create(&t, NULL, worker, NULL));
    CHECK(!pthread_mutex_unlock(&ready));
    CHECK(!pthread_join(t, &result) && !result);
    CHECK(!inspect("parent", "parent", 1));
    CHECK(write(1, "identity ok\n", 12) == 12);
    return 0;
}
'''
class ProcIdentity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def oracle(self):
        binary = self.cwd / 'identity'
        subprocess.run(['cc', '-O2', '-pthread', '-x', 'c', '-', '-o', binary], cwd=self.cwd,
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'identity ok\n')
        return binary, native

    def test_native(self):
        self.oracle()

    def test_guest(self):
        binary, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/identity', binary, '--', '/identity'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'ProcIdentity', 'ProcIdentityFlow', 'ProcIdentityLaw', 'Frame', 'Words', 'Samples', 'Charges', 'Logic'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcIdentity.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, declaration, pair in (
            ('tag != 5', 'tag != 6', 'PiAdmitted',
             ('eq tag (lit 0x5)', 'eq tag (lit 0x6)')),
            ('i < 256', 'i < 64', 'PiLive',
             ('lt j (lit 0x100)', 'lt j (lit 0x40)')),
            ('i < 256', 'i < 257', 'PiLive',
             ('lt j (lit 0x100)', 'lt j (lit 0x101)')),
            ('s == 5 goto next', 's == 6 goto next', 'PiLive',
             ('eq s (lit 0x5) skip', 'eq s (lit 0x6) skip')),
            ('i < 15', 'i < 16', 'PiBounded',
             ('lt next (lit 0xf)', 'lt next (lit 0x10)')),
            ('v = load64 leader 32', 'v = load64 leader 40', 'PiSources',
             ('read64 leader (lit 0x20)', 'read64 leader (lit 0x28)')),
            ('piLine out label v 1\nif ok == 0 goto bad\nv = load64 leader Job_pgid',
             'piLine out label 1001 1\nif ok == 0 goto bad\nv = load64 leader Job_pgid', 'PiSources',
             ('field piGid owner', 'field piGid (lit 0x3e9)')),
            ('signalState leader self', 'signalState self self', 'PiSources',
             ('signals leader self', 'signals self self')),
            ('c = 110', 'c = 114', 'ArchFlow_piComm_scan', None),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'ProcIdentity.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.cwd / 'ProcIdentity.form').write_text(source.replace(before, after))
                plan = (HERE / 'ProcIdentityFlow.form').read_text()
                if pair:
                    self.assertEqual(plan.count(pair[0]), 1)
                    plan = plan.replace(*pair)
                (self.cwd / 'ProcIdentityFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ProcIdentity [0-9a-f]{64}$',
                                         b'module ProcIdentity ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
