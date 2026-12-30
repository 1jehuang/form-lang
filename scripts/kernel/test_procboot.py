"""Boot proc namespace, native path comparison and repinned proof checks."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <sys/stat.h>
#include <sys/syscall.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    static const char *paths[] = {
        "/proc/self/cmdline", "/proc/self/environ", "/proc/self/auxv", "/proc/self/comm",
        "/proc/self/status", "/proc/self/maps", "/proc/self/statm",
        "/proc/meminfo", "/proc/uptime", "/proc/version", "/proc/sys/kernel/hostname",
        "/proc/sys/kernel/ostype", "/proc/sys/kernel/osrelease",
        "/proc/sys/kernel/domainname", "/proc/sys/kernel/pid_max"
    };
    struct stat st;
    CHECK(!stat("/proc/sys", &st) && S_ISDIR(st.st_mode));
    CHECK(!stat("/proc/sys/kernel", &st) && S_ISDIR(st.st_mode));
    for (unsigned i = 0; i < sizeof paths / sizeof *paths; ++i) {
        CHECK(!stat(paths[i], &st) && S_ISREG(st.st_mode));
        CHECK(st.st_mode & S_IRUSR);
        if (i == 1 || i == 2) CHECK(!(st.st_mode & 077));
        int fd = open(paths[i], O_RDONLY);
        CHECK(fd >= 0);
        char c;
        ssize_t n = read(fd, &c, 1);
        CHECK(n == 1 || (i == 1 && n == 0));
        CHECK(close(fd) == 0);
    }
    CHECK(stat("/proc/sys/kernel/no_such_procboot_entry", &st) == -1 && errno == ENOENT);
    puts("proc ok");
    return 0;
}
'''


class ProcBoot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def probe(self):
        binary = self.cwd / 'probe'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=PROBE.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'proc ok\n')
        return binary, native

    def test_native(self):
        self.probe()

    def test_guest(self):
        binary, native = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/probe', binary, '--', '/probe'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for file in HERE.glob('*.form'):
            shutil.copyfile(file, self.cwd / file.name)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        source, plans = self.cwd / 'ProcBoot.form', self.cwd / 'ProcBootFlow.form'
        code, flow = source.read_text(), plans.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'ProcBoot.form', frame], cwd=self.cwd,
                                  capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)

        # Both lookup routines have the same null guard. Pair each with
        # its own continuation, leaving the sibling and both laws intact.
        def null_guard(law, proc, continuation):
            start = f'proc {proc} node\nlocal t v\nif node == '
            tail = f' miss (read64 t (lit 0xb0) (fun (v : V) => eq v z miss {continuation}))'
            return (law, start + '0', start + '1', ('eq node z' + tail, 'eq node (lit 0x1)' + tail))

        # Change executable and plan together, keeping the independent laws.
        for failed, old, new, pair in [
            ('PBRegistrationChecked', 'pbAuxv\nv = call nsAdd p 0x8100',
             'pbAuxv\nv = call nsAdd p 0x8124',
             ('pbAuxv (lit 0x8100)', 'pbAuxv (lit 0x8124)')),
            ('PBRegistrationChecked', 'p = addr pbEnviron\nv = call nsAdd p 0x8100 p zero zero\nif v == zero',
             'p = addr pbEnviron\nv = call nsAdd p 0x8100 p zero zero\nif v == 1',
             ('add pbEnviron (lit 0x8100) (lit 0x8) (s4)',
              'insert pbEnviron (lit 0x8100) pbEnviron z z (fun (v : V) => '
              'eq v (lit 0x1) miss (write64 t (lit 0x8) v s4))')),
            null_guard('PBMembershipChecked', 'procTag', 's0'),
            null_guard('PBFilesChecked', 'procFilesTag', 'maximum'),
            ('PBMembershipChecked', 'load64 t 120', 'load64 t 112',
             ('test (lit 0x78)', 'test (lit 0x70)')),
            ('ArchFlow_procTag', 'return 16', 'return 15', None),
        ]:
            with self.subTest(change=new):
                self.assertEqual(code.count(old), 1, old)
                source.write_text(code.replace(old, new))
                if pair:
                    self.assertEqual(flow.count(pair[0]), 1)
                plans.write_text(flow.replace(*pair) if pair else flow)
                profile.write_bytes(original)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                      rb'([0-9a-f]{64})\n', stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module ProcBoot [0-9a-f]{64}$',
                                         b'module ProcBoot ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr,
                                 f'declaration {failed} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
