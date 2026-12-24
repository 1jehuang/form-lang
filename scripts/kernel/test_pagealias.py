"""Pinned MAP_SHARED lifetime, write authority and proof admission."""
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
#include <fcntl.h>
#include <stdio.h>
#include <sys/mman.h>
#include <unistd.h>

int main(void) {
    int rw = open("alias.dat", O_CREAT|O_TRUNC|O_RDWR, 0600);
    static char page[4096] = "A";
    if (rw < 0 || write(rw, page, sizeof page) != sizeof page) return 1;
    int ro = open("alias.dat", O_RDONLY);
    if (ro < 0) return 2;
    char *a = mmap(NULL, 4096, PROT_READ, MAP_SHARED, rw, 0);
    char *b = mmap(NULL, 4096, PROT_READ, MAP_SHARED, ro, 0);
    if (a == MAP_FAILED || b == MAP_FAILED || *b != 'A') return 3;
    if (mprotect(a, 4096, PROT_NONE) || mprotect(a, 4096, PROT_READ|PROT_WRITE)) return 4;
    *a = 'B';
    if (*(volatile char *)b != 'B') return 5;
    errno = 0;
    if (mprotect(b, 4096, PROT_READ|PROT_WRITE) != -1 || errno != EACCES) return 6;
    if (mmap(b, 4096, PROT_READ|PROT_WRITE, MAP_FIXED|MAP_PRIVATE, rw, 0) != b) return 7;
    *b = 'C';
    if (*a != 'B') return 8;
    if (mmap(a, 4096, PROT_READ|PROT_WRITE, MAP_FIXED|MAP_ANONYMOUS|MAP_PRIVATE, -1, 0) != a) return 9;
    if (*a != 0) return 10;
    *a = 'D';
    char *c = mmap(NULL, 4096, PROT_READ, MAP_SHARED, ro, 0);
    if (c == MAP_FAILED || *c != 'B' || munmap(c, 4096)) return 11;
    puts("alias ok");
}
'''


class PageAlias(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        exe = self.cwd / 'alias'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', exe], input=PROBE.encode(), check=True)
        out = subprocess.check_output([exe], cwd=self.cwd, timeout=10)
        self.assertEqual(out, b'alias ok\n')
        return exe, out

    def test_linux_reference(self):
        self.native()

    def test_guest(self):
        exe, native = self.native()
        run = subprocess.run([KERNEL, '--tcg', '--report', '--memory', '256',
                              '--elf', '/alias', exe, '--', '/alias'], cwd=self.cwd,
                             capture_output=True, timeout=45)
        self.assertEqual((run.returncode, run.stdout),
                         (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'), run.stderr)

    def test_repinned(self):
        for source in HERE.glob('*.form'):
            shutil.copyfile(source, self.cwd / source.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'Pages.form', frame],
                                  cwd=self.cwd, capture_output=True, timeout=600)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        for before, after, declaration, plan in (
            ('call shareRef prior 0', 'call shareRef prior 1', 'ArchFlow_vmView_emit', None),
            ('call shareRef bits 0', 'call shareRef bits 1', 'ArchFlow_pgEdit_emit', None),
            ('bits & 0xc0000000000000', 'bits & 0x40000000000000', 'ArchFlow_pgEdit_emit', None),
            ('if perms >= 4 goto abort', 'if perms >= 5 goto abort', 'aliasDenied',
             ('lt perms (lit 0x4)', 'lt perms (lit 0x5)')),
            ('tmp = bits & 0x80000000000000', 'tmp = bits & 0x40000000000000', 'aliasDenied',
             ('band bits (lit 0x80000000000000)', 'band bits (lit 0x40000000000000)')),
        ):
            with self.subTest(change=after):
                profile.write_text(pinned)
                pages = (HERE / 'Pages.form').read_text()
                self.assertEqual(pages.count(before), 1)
                (self.cwd / 'Pages.form').write_text(pages.replace(before, after))
                flow = (HERE / 'EditFlow.form').read_text()
                if plan:
                    self.assertEqual(flow.count(plan[0]), 1)
                    flow = flow.replace(*plan)
                (self.cwd / 'EditFlow.form').write_text(flow)
                stale = check()
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                profile.write_text(re.sub(r'(?m)^module Pages [0-9a-f]{64}$',
                                          'module Pages ' + digest[1].decode(), pinned))
                rejected = check()
                self.assertEqual(rejected.returncode, 1)
                self.assertIn(declaration.encode(), rejected.stderr)
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
