"""Run after the normal Form Kernel build. Never boot a mutated image."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


SOURCE = Path(__file__).resolve().parent
ROOT = SOURCE.parents[1]
FORM = ROOT / 'form'
KERNEL = ROOT / '.lake/serverless/form-kernel'


class ForkAlias(unittest.TestCase):
    def setUp(self):
        sandbox = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(sandbox.cleanup)
        self.cwd = Path(sandbox.name)

    def execute(self, *args, check=True):
        timeout = 600 if '--proof-frame' in args else 60
        return subprocess.run(args, cwd=self.cwd, timeout=timeout, check=check,
                              stdin=subprocess.DEVNULL, capture_output=True)

    def test_repinned_mutations(self):
        # Change both Sys and its plan. Re-pin only the source closure.
        # Synchronize the opaque archive proof branch, forcing the shared law to reject.
        mode = 'let registered := frame (plus phys (lit 0xffff800000000000)) z'
        cases = [
            ('Alias', 'shareRef bits 1', 'shareRef bits 0', 'refOp bits (lit 0x1) doneRef', 'refOp bits z doneRef'),
            ('Alias', 'shareRef bits 0', 'shareRef bits 1', 'refOp bits z doneRef', 'refOp bits (lit 0x1) doneRef'),
            ('Alias', 'spJudge child 0 0', 'spJudge child 1 0', mode, mode[:-1] + '(lit 0x1)'),
            ('Alias', 'store64 slot bits\ncall shareRef', 'store64 slot child\ncall shareRef',
             'store target z bits (refOp', 'store target z (plus phys (lit 0xffff800000000000)) (refOp'),
        ]
        for law, old, new in [('Alias', '0x80f0000000000c02', '0x80f0000000000800'),
                              ('Alias', '0x80f0000000000800', '0x80d0000000000800'),
                              ('Alias', '0x8070000000000000', '0x8060000000000000'),
                              ('Encoding', '0xff0fffffffffff9f', '0xfe0fffffffffff9f')]:
            cases.append((law, old, new, old, new))
        for path in SOURCE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        frame = self.cwd / 'frame'
        cmd = FORM, '--proof-frame', 'AddressSpace.form', frame
        self.execute(*cmd)
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.cwd / 'Architecture.form'
        original = profile.read_bytes()
        for law, old, new, before, after in cases:
            with self.subTest(law=law, mutation=new):
                profile.write_bytes(original)
                for file, a, b in [('AddressSpace.form', old, new), ('AddressSpaceFlow.form', before, after),
                                   ('ForkSafety.form', before, after)]:
                    text = (SOURCE / file).read_text()
                    self.assertEqual(text.count(a), 0 if file == 'ForkSafety.form' and law == 'Encoding' else 1)
                    (self.cwd / file).write_text(text.replace(a, b))
                stale = self.execute(*cmd, check=False)
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                update, count = re.subn(rb'(?m)^module AddressSpace [0-9a-f]{64}$',
                                        b'module AddressSpace ' + digest[1], original)
                self.assertEqual(count, 1)
                profile.write_bytes(update)
                rejected = self.execute(*cmd, check=False)
                self.assertEqual(rejected.returncode, 1)
                expected = f'declaration Fork{law}Checked failed type checking\n'
                self.assertEqual(rejected.stderr, expected.encode())
                self.assertEqual(frame.read_bytes(), good)

    def reference(self):
        binary = self.cwd / 'alias'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       cwd=self.cwd, input=PROBE.encode(), check=True, timeout=30)
        native = self.execute(binary).stdout
        self.assertEqual(native, b'43 7\n')
        return binary, native

    def test_native(self):
        self.reference()

    def test_guest(self):
        binary, native = self.reference()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = self.execute(KERNEL, backend, '--report', '--memory', '256',
                                      '--elf', '/alias', binary, '--', '/alias', check=False)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


PROBE = r'''
#define _GNU_SOURCE
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

int main(void) {
    static char page[4096];
    int fd = open("fork.data", O_CREAT | O_RDWR | O_TRUNC, 0600);
    if (fd < 0 || write(fd, page, sizeof page) != sizeof page) return 1;
    int rw = PROT_READ | PROT_WRITE;
    volatile unsigned char *alias = mmap(NULL, 4096, rw, MAP_SHARED, fd, 0);
    volatile unsigned char *local = mmap(NULL, 4096, rw, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (alias == MAP_FAILED || local == MAP_FAILED || close(fd)) return 2;
    *alias = 41;
    *local = 7;
    for (int i = 0; i < 2; ++i) {
        long pid = syscall(SYS_fork);
        if (pid < 0) return 3;
        if (pid == 0) {
            if (*alias != 41 + i || *local != 7) _exit(4);
            ++*alias;
            *local = 99;
            // First child relies on spaceDrop, second unmaps explicitly.
            if (i && munmap((void *)alias, 4096)) _exit(5);
            _exit(0);
        }
        int status = -1;
        if (syscall(SYS_wait4, pid, &status, 0, NULL) != pid || status) return 6;
        if (*alias != 42 + i || *local != 7) return 7;
    }
    printf("%u %u\n", (unsigned)*alias, (unsigned)*local);
    return munmap((void *)alias, 4096) || munmap((void *)local, 4096);
}
'''

if __name__ == '__main__':
    unittest.main()
