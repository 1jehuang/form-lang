"""Compare the syscall catalog with Linux headers and probe private I/O metadata."""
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
#include <stdio.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { printf("failure line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define ERROR(e, ...) do { errno = 0; CHECK(syscall(__VA_ARGS__) == -1 && errno == (e)); } while (0)
#define GET(who) syscall(SYS_ioprio_get, 1, (who))
#define SET(who, value) syscall(SYS_ioprio_set, 1, (who), (value))
int main(void) {
    long tid = syscall(SYS_gettid);
    CHECK(tid > 0);
    CHECK(syscall(SYS_personality, 0xffffffffUL) == 0);
    CHECK(syscall(SYS_personality, 0UL) == 0);
#ifdef GUEST_ONLY
    CHECK(GET(0) == 0);
    ERROR(EPERM, SYS_personality, 0x40000UL);
    CHECK(syscall(SYS_personality, -1L) == 0);
#endif
    CHECK(SET(0, 0) == 0 && GET(tid) == 0);
    for (int level = 0; level != 8; ++level) {
        CHECK(SET(tid, 0x4000 + level) == 0);
        CHECK(GET(0) == 0x4000 + level);
        CHECK(SET(0, 0x6000 + level) == 0);
        CHECK(GET(tid) == 0x6000 + level);
    }
    CHECK(SET(0, 0x100004003UL) == 0);
    ERROR(EINVAL, SYS_ioprio_get, 4, 0);
    ERROR(EINVAL, SYS_ioprio_set, 0, 0, 0);
    ERROR(ESRCH, SYS_ioprio_get, 1, 0x7fffffff);
    ERROR(ESRCH, SYS_ioprio_set, 1, 0x7fffffff, 0);
    ERROR(EINVAL, SYS_ioprio_set, 1, 0, 1);
    ERROR(EINVAL, SYS_ioprio_set, 1, 0, 0x8000);
    ERROR(EPERM, SYS_ioprio_set, 1, 0, 0x2000);
#ifdef GUEST_ONLY
    ERROR(EOPNOTSUPP, SYS_ioprio_get, 2, 0);
    ERROR(EOPNOTSUPP, SYS_ioprio_set, 3, 0, 0);
    ERROR(EOPNOTSUPP, SYS_ioprio_set, 1, 0, 0x4008);
    ERROR(EINVAL, SYS_ioprio_set, 1, 0, 0x10000);
#endif
    CHECK(GET(0) == 0x4003);
    int status, child = fork();
    CHECK(child >= 0);
    if (!child) {
#ifdef GUEST_ONLY
        ERROR(EPERM, SYS_ioprio_set, 1, tid, 0);
        ERROR(EPERM, SYS_ioprio_get, 1, tid);
#endif
        _exit(GET(0) != 0x4003 || SET(0, 0) || GET(0) != 0);
    }
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    CHECK(GET(tid) == 0x4003);
    CHECK(SET(0, 0) == 0 && GET(tid) == 0);
    puts("ABI policy");
    return 0;
}
'''


class AbiPolicy(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def compile_probe(self, *flags):
        binary = self.cwd / 'abipolicy'
        subprocess.run(['cc', '-O2', '-Wall', *flags, '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def reference(self):
        result = subprocess.run([self.compile_probe()], cwd=self.cwd,
                                capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue(result.stdout.endswith(b'ABI policy\n'))
        return result.stdout

    def test_linux_syscall_names(self):
        # The Form policy and published list could both misname the same
        # number. Use the native x86-64 Linux headers as a third source.
        macros = subprocess.check_output(
            ['cc', '-m64', '-E', '-dM', '-x', 'c', '-include', 'asm/unistd_64.h', '/dev/null'],
            text=True, timeout=30)
        linux = {name: int(key) for name, key in
                 re.findall(r'(?m)^#define __NR_(\w+)\s+(\d+)$', macros)}
        self.assertIn('clone3', linux)
        highest = max(linux.values())
        policy = (HERE / 'SyscallPolicy.form').read_text()
        rows = re.findall(r'let sys_(\w+) := (?:core|compat) Gate_K(\d+) ', policy)
        self.assertTrue(rows)
        for name, key in rows:
            # The guest may implement calls newer than the host headers.
            if int(key) <= highest or name in linux:
                self.assertEqual(linux.get(name), int(key), name)

    def test_native(self):
        self.reference()

    def test_guest(self):
        native = self.reference()
        binary = self.compile_probe('-DGUEST_ONLY')
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/abipolicy', binary, '--', '/abipolicy'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        frame = self.cwd / 'frame'
        profile = self.cwd / 'Architecture.form'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Identity.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        initial = check()
        self.assertEqual(initial.returncode, 0, initial.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for body, plan in (
            (('if target != self goto denied', 'if target == self goto denied'),
             ('eq target self (eq nr (lit 0xfc) get (eq nr (lit 0xfb) set invalid)) denied',
              'eq target self denied (eq nr (lit 0xfc) get (eq nr (lit 0xfb) set invalid))')),
            (('if which != 1 goto invalid', 'if which != 4 goto invalid'),
             ('eq which one io invalid', 'eq which (lit 0x4) io invalid')),
            (('if nr != 251 goto invalid', 'if nr != 250 goto invalid'),
             ('eq nr (lit 0xfb) set invalid', 'eq nr (lit 0xfa) set invalid')),
            (('base = value & 0xfffffff8', 'base = value & 0xfffffff0'),
             ('let base := band value (lit 0xfffffff8);\n    let user',
              'let base := band value (lit 0xfffffff0);\n    let user')),
            (('store64 self value 488', 'store64 self value 496'),
             ('write64 self offset value done', 'write64 self (lit 0x1f0) value done')),
            (('if which != 0xffffffff goto denied', 'if which != 0xfffffffe goto denied'),
             ('eq which (lit 0xffffffff) done denied', 'eq which (lit 0xfffffffe) done denied')),
        ):
            with self.subTest(guard=body[0]):
                for module, changes, failure in (
                    ('Identity', body, 'ArchFlow_identityAbi'),
                    ('IdentityFlow', plan, 'identityAbiSafe'),
                ):
                    if module == 'Identity':
                        shutil.copyfile(HERE / 'IdentityFlow.form', self.cwd / 'IdentityFlow.form')
                    source = HERE / (module + '.form')
                    text = source.read_text()
                    self.assertEqual(text.count(changes[0]), 1)
                    (self.cwd / source.name).write_text(text.replace(*changes))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    updated, count = re.subn(rb'(?m)^module Identity [0-9a-f]{64}$',
                                             b'module Identity ' + digest[1], profile.read_bytes())
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr.decode(),
                                     f'declaration {failure} failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
