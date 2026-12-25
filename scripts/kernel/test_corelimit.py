"""RLIMIT_CORE policy only. All native setters run in a disposable process."""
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
#include <string.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(p) do { if (!(p)) { printf("failed %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(e, call) do { errno = 0; CHECK((call) == -1 && errno == (e)); } while (0)
#define GET(p) syscall(SYS_getrlimit, 4, (p))
#define SET(p) syscall(SYS_setrlimit, 4, (p))
#define PR(pid, p, q) syscall(SYS_prlimit64, (pid), 4, (p), (q))
typedef struct { unsigned long soft, hard; } Pair;
static int matches(unsigned long soft, unsigned long hard) {
    Pair p = {7, 3};
    return !GET(&p) && p.soft == soft && p.hard == hard;
}
static void *worker(void *arg) {
    Pair *next = arg, old = {7, 3};
    if (PR(syscall(SYS_gettid), next, &old) || old.soft != next->hard ||
        old.hard != next->hard || !matches(0, next->hard)) return arg;
    return NULL;
}
int main(int argc, char **argv) {
    if (argc == 3) return !matches(0, 0);  // exec in the child
    int root = argc == 2 && !strcmp(argv[1], "root");
    Pair p, old, bad = {2, 1}, zero = {0, 0}, raised = {1, 1};
    CHECK(!GET(&p));
    if (root) {
        CHECK(!getuid() && !p.soft && p.hard == ~0UL);
        Pair inf = {~0UL, ~0UL};
        CHECK(!SET(&inf) && matches(~0UL, ~0UL));
    } else if (argc == 2) {
        CHECK(getuid() && !p.soft && !p.hard);
        FAIL(EPERM, SET(&raised));
        FAIL(EPERM, PR(0, &raised, NULL));
    }
    FAIL(EFAULT, GET(NULL));
    FAIL(EFAULT, SET(NULL));
    FAIL(EFAULT, PR(0, (void *)1, NULL));
    FAIL(ESRCH, PR(-1, NULL, &old));
    FAIL(EINVAL, SET(&bad));
    CHECK(!PR(0, NULL, NULL));
    unsigned long cap = p.hard < 4096 ? p.hard : 4096;
    Pair next = {0, cap};
    CHECK(!SET(&next));
    old = (Pair){cap, cap};
    CHECK(!PR(getpid(), &old, &old) && !old.soft && old.hard == cap);
    CHECK(matches(cap, cap));
    FAIL(EINVAL, PR(0, &bad, &old));
    CHECK(matches(cap, cap));
    pthread_t thread;
    void *rc;
    CHECK(!pthread_create(&thread, NULL, worker, &next));
    CHECK(!pthread_join(thread, &rc) && !rc && matches(0, cap));
    Pair full = {cap, cap};
    // Linux applies the new pair before an old-limit copyout failure.
    FAIL(EFAULT, PR(0, &full, (void *)1));
    CHECK(matches(cap, cap));
    int pipefd[2], status;
    CHECK(!pipe(pipefd));
    pid_t pid = fork();
    CHECK(pid >= 0);
    if (!pid) {
        char ch;
        close(pipefd[1]);
        CHECK(read(pipefd[0], &ch, 1) == 1 && matches(0, 0));
        execl(argv[0], argv[0], "exec", "child", (char *)NULL);
        return 99;
    }
    close(pipefd[0]);
    CHECK(!PR(pid, &zero, &old) && old.soft == cap && old.hard == cap);
    CHECK(write(pipefd[1], "x", 1) == 1);
    close(pipefd[1]);
    CHECK(waitpid(pid, &status, 0) == pid && !status && matches(cap, cap));
    CHECK(!SET(&zero) && matches(0, 0));
    if (root) CHECK(!PR(0, &raised, NULL) && matches(1, 1));
    puts("core limit ABI");
    return 0;
}
'''


class LimitFrames:
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def check_repinned(self, family, cases):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Platform.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        initial = check()
        self.assertEqual(initial.returncode, 0, initial.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for segment, law, body, plan in cases:
            with self.subTest(guard=body[0]):
                profile.write_bytes(pinned)
                shutil.copyfile(HERE / 'PlatformFlow.form', self.cwd / 'PlatformFlow.form')
                for module, changes, failure in (
                    ('Platform', body, 'ArchFlow_platform' + segment),
                    ('PlatformFlow', plan, family + law + 'Checked'),
                ):
                    source = HERE / (module + '.form')
                    text = source.read_text()
                    if module == 'Platform':
                        proc = segment.split('_')[0]
                        pattern = rf'^proc platform{proc} .*?^end$'
                    else:
                        suffix = {'Route': 'Routes', 'Owner': 'Plan', 'Pair': 'Input'}[law]
                        pattern = rf'^def {family}{suffix} .*?(?=^\S|\Z)'
                    matches = list(re.finditer(pattern, text, re.M | re.S))
                    self.assertEqual(len(matches), 1, pattern)
                    match = matches[0]
                    self.assertEqual(match[0].count(changes[0]), 1, changes)
                    (self.cwd / source.name).write_text(
                        text[:match.start()] + match[0].replace(*changes) + text[match.end():])
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Platform [0-9a-f]{64}$',
                                             b'module Platform ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {failure} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


class CoreLimit(LimitFrames, unittest.TestCase):
    def reference(self):
        binary = self.cwd / 'corelimit'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-pthread', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, cwd=self.cwd, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)
        self.assertEqual((result.returncode, result.stdout), (0, b'core limit ABI\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.reference()

    def test_guest(self):
        from test_distro_boot import LOADER, archive, copy_public
        binary, native = self.reference()
        root, image = self.cwd / 'image', self.cwd / 'boot.cpio'
        for name in ('lib64', 'usr/lib'):
            (root / name).mkdir(parents=True)
        copy_public(Path(LOADER), root / LOADER[1:])
        copy_public(Path('/usr/lib/libc.so.6'), root / 'usr/lib/libc.so.6')
        shutil.copy(binary, root / 'corelimit')
        archive(root, image)
        for backend in ('--kvm', '--tcg'):
            for mode, options in [('ordinary', ['--elf', '/corelimit', binary]),
                                  ('root', ['--root', '--initramfs', image])]:
                with self.subTest(backend=backend, mode=mode):
                    result = subprocess.run([KERNEL, backend, '--report', '--memory', '512',
                                             *options, '--', '/corelimit', mode], cwd=self.cwd,
                                            stdin=subprocess.DEVNULL, capture_output=True, timeout=90)
                    self.assertEqual((result.returncode, result.stdout),
                                     (0, b'Form Kernel: x86_64\n' + native +
                                      b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        self.check_repinned('Core', (
            ('Call_rest', 'Route', ('platformCore 0 0 b', 'platformCore 0 b 0'),
             ('core z z b', 'core z b z')),
            ('Call_rest', 'Route', ('if id == 4 goto coreSet', 'if id == 5 goto coreSet'),
             ('eq ident (lit PlatformHex4) (core z b z', 'eq ident (lit 0x5) (core z b z')),
            ('Call_rest', 'Route', ('platformCore id c d', 'platformCore 0 c d'),
             ('core ident c d', 'core z c d')),
            ('Core', 'Owner', ('leader = load64 task 16', 'leader = load64 task 8'),
             ('let pair := lit PlatformHex10;\n  let fail := fun (e : V) => ret (wrap z e);\n  lookup who',
              'let pair := lit 0x8;\n  let fail := fun (e : V) => ret (wrap z e);\n  lookup who')),
            ('Core', 'Owner', ('if uid != 0 goto input', 'if uid == 0 goto input'),
             ('eq uid z (use (lit 0xffffffffffffffff)) (use hi)',
              'eq uid z (use hi) (use (lit 0xffffffffffffffff))')),
            ('Core_input', 'Pair', ('if soft > hard goto invalid\nif uid',
                                    'if soft > soft goto invalid\nif uid'),
             ('lt hard soft (fail', 'lt soft soft (fail')),
            ('Core_input', 'Pair', ('input:\nif src == 0 goto output\nok = call userOk src 16 0',
                                    'input:\nif src == 0 goto output\nok = call userOk src 8 0'),
             ('probe src pair z (fun (r', 'probe src (lit 0x8) z (fun (r')),
            ('Core_input', 'Pair', ('if hard > oldHard', 'if soft > oldHard'),
             ('lt cap hard (fail one)', 'lt cap soft (fail one)')),
            ('Core_input', 'Pair', ('if uid == 0 goto commit', 'if uid == 1 goto commit'),
             ('eq uid z commit', 'eq uid one commit')),
            ('Core_input', 'Pair', ('store64 leader 1 CoreBank_valid', 'store64 leader 0 CoreBank_valid'),
             ('write64 g (lit 0x5d0) one', 'write64 g (lit 0x5d0) z')),
            ('Core_input', 'Pair', ('store64 dst oldHard 8', 'store64 dst oldSoft 8'),
             ('write64 dst (lit PlatformHex8) cap (ret z)', 'write64 dst (lit PlatformHex8) lo (ret z)')),
            ('Core_input', 'Pair', ('userOk dst 16 1\nif ok == 0 goto fault\nstore64 dst oldSoft',
                                    'userOk dst 16 0\nif ok == 0 goto fault\nstore64 dst oldSoft'),
             ('probe dst pair one (fun (w', 'probe dst pair z (fun (w')),
        ))


if __name__ == '__main__':
    unittest.main()
