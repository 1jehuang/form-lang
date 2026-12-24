"""Compare Linux mseal inheritance and image retirement with the guest."""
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
#include <errno.h>
#include <pthread.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define PAGE 4096
static char *const base = (char *)0x300000000000UL;
static int seal(char *p) { return syscall(462, p, PAGE, 0UL); }
static int locked(char *p) {
    return mprotect(p, PAGE, PROT_READ) == -1 && errno == EPERM;
}
static void *worker(void *arg) {
    return locked(base) && !seal(base + 2*PAGE) ? NULL : arg;
}
int main(int argc, char **argv) {
    int status;
    CHECK(mmap(base, 3*PAGE, PROT_READ|PROT_WRITE,
               MAP_ANONYMOUS|MAP_PRIVATE|MAP_FIXED_NOREPLACE, -1, 0) == base);
    if (argc == 2) {
        // Reuse exactly the old sealed addresses, without replacing any live VMA.
        CHECK(!mprotect(base, 3*PAGE, PROT_READ));
        CHECK(!munmap(base, 3*PAGE));
        if (argv[1][0] == 'f') puts("execseals ok");
        return 0;
    }
    CHECK(!seal(base));
    pthread_t thread;
    void *rc;
    CHECK(!pthread_create(&thread, NULL, worker, base));
    CHECK(!pthread_join(thread, &rc) && !rc && locked(base + 2*PAGE));
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        CHECK(locked(base) && locked(base + 2*PAGE));
        CHECK(!seal(base + PAGE) && locked(base + PAGE));
        _exit(0);
    }
    CHECK(waitpid(child, &status, 0) == child && !status);
    CHECK(!mprotect(base + PAGE, PAGE, PROT_READ));
    child = vfork();
    if (!child) {
        execl(argv[0], argv[0], "borrower", (char *)NULL);
        _exit(98);
    }
    CHECK(child > 0 && waitpid(child, &status, 0) == child && !status);
    CHECK(locked(base) && locked(base + 2*PAGE));
    CHECK(execl("/missing-execseals", "missing", (char *)NULL) == -1 && errno == ENOENT);
    CHECK(locked(base) && locked(base + 2*PAGE));
    execl(argv[0], argv[0], "final", (char *)NULL);
    return 99;
}
'''


class ExecSeals(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'execseals'
        subprocess.run(['cc', '-pthread', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'execseals ok\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/execseals', binary, '--', '/execseals'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', module + '.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        for module, law, changes in (
            ('Replace', 'checkedExecTimers', [
                ('ok = leader + 1536', 'ok = leader + 1544', 'plus leader (lit 0x600)', 'plus leader (lit 0x608)'),
                ('call kZero ok 512', 'call kZero ok 504', '(lit 0x200) (fun (unsealed', '(lit 0x1f8) (fun (unsealed'),
                ('ok = leader + 1536', 'ok = self + 1536', 'plus leader (lit 0x600)', 'plus self (lit 0x600)'),
                ('call kZero ok 512', 'call kZero ok 256', None, 'ArchFlow_replaceCall'),
            ]),
            ('Clone', 'checkedSealGroup', [
                ('kCopy dst src 7168', 'kCopy dst src 512', '(lit 0x1c00) (fun (unused', '(lit 0x200) (fun (unused'),
                ('src = leader + 1024', 'src = parent + 1024', '(groupBase leader)', '(groupBase parent)'),
                ('store64 child leader 16', 'store64 child child 16', 'fieldAt (lit 0x10) leader', 'fieldAt (lit 0x10) child'),
                ('store64 child 0 Group_ticks', 'store64 child 0 1536', 'fieldAt (lit 0x438)', 'fieldAt (lit 0x600)'),
                ('if policy == cloneVfork goto process', 'if policy == cloneFork goto process',
                 'process (eq policy (lit 0x4111) process thread)',
                 'process (eq policy (lit 0x11) process thread)'),
                ('dst = child + 1024', 'dst = child + 1536', None, 'ArchFlow_cloneCall_group'),
            ]),
        ):
            profile.write_text(pinned)
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for old, new, plan, change in changes:
                with self.subTest(change=new):
                    profile.write_text(pinned)
                    for suffix, before, after in (('', old, new), ('Flow', plan, change)):
                        name = module + suffix + '.form'
                        text = (HERE / name).read_text()
                        if before:
                            self.assertEqual(text.count(before), 1, before)
                            text = text.replace(before, after)
                        (self.cwd / name).write_text(text)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    profile.write_text(re.sub(rf'(?m)^module {module} [0-9a-f]{{64}}$',
                                              f'module {module} {digest[1].decode()}', pinned))
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    expected = law if plan else change
                    self.assertEqual(rejected.stderr,
                                     f'declaration {expected} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
