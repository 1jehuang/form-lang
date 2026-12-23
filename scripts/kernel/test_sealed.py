"""End-exclusive seals, refusal without partial publication, and repinned guard violations."""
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
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>
#define OK(x) do { if (!(x)) return __LINE__; } while (0)
#define DENY(x,e) do { errno=0; OK((x)==-1 && errno==(e)); } while (0)
#define SEAL(a,n) syscall(462,a,(long)(n),0UL)
int main(int argc, char **argv) {
    const int rw=PROT_READ|PROT_WRITE, r=PROT_READ;
    const long p=4096;
    char *a=mmap(0,80*p,rw,MAP_ANONYMOUS|MAP_PRIVATE,-1,0);
    OK(a!=MAP_FAILED);
    if (SEAL(a,0) && argc==1 && errno==ENOSYS) return 77;
    OK(!SEAL(a,0));
    DENY(SEAL(a+1,p),EINVAL);
    DENY(SEAL(a,-1),EINVAL);
    DENY(syscall(462,a,p,1UL),EINVAL);
    OK(!munmap(a+p,p));
    DENY(SEAL(a,p+1),ENOMEM);
    OK(!mprotect(a,p,r));
    OK(!mprotect(a,p,rw));
    OK(!SEAL(a+5*p,1));
    OK(!SEAL(a+4*p,p));       /* extend left */
    OK(!SEAL(a+5*p,p+1));    /* extend right */
    OK(!SEAL(a+5*p,1));       /* must not shrink */
    OK(!mprotect(a+3*p,p,r));
    OK(!mprotect(a+7*p,p,r));
    for (int i=4;i<=6;i++) DENY(mprotect(a+i*p,p,r),EPERM);
    a[6*p]=92;
    OK(!mprotect(a+9*p,p,PROT_NONE));
    OK(!SEAL(a+9*p,p));
    DENY(mprotect(a+9*p,p,r),EPERM);
    DENY(madvise(a+9*p,p,MADV_DONTNEED),EPERM);
    if (argc>1) {
        /* Bounded guest inventory: full never evicts a previous record. */
        int full=0;
        for (int i=11;i<79;i+=2) {
            if (SEAL(a+i*p,p)) {
                OK(errno==ENOMEM);
                OK(!mprotect(a+i*p,p,r));
                full=1;
                break;
            }
        }
        OK(full);
        DENY(munmap(a+4*p,p),EPERM);
        DENY(munmap(a+11*p,p),EPERM);
        OK(!SEAL(a+6*p,p));
    }
    OK(a[6*p]==92);
    puts("seal 92");
}
"""


class Sealed(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'sealed'
        subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        r = subprocess.run([self.probe()], capture_output=True, timeout=15)
        if r.returncode == 77:
            self.skipTest('mseal unavailable')
        self.assertEqual((r.returncode, r.stdout), (0, b'seal 92\n'))

    def test_guest(self):
        binary = self.probe()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                r = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/sealed', binary, '--', '/sealed', 'bounded'],
                                   cwd=binary.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=45)
                self.assertEqual((r.returncode, r.stdout), (0, b'Form Kernel: x86_64\nseal 92\n'
                                 b'\nForm Kernel: exit 0x0 \n'), r.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Sealed', 'SealedFlow', 'SealedLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Sealed.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('SealOwner', 'endVA = a + n', 'endVA = a + 4096',
                 'scan a (plus a n)', 'scan a (plus a (lit 0x1000))'),
                ('SealIntersects', 'if a < hi goto hit', 'if endVA < hi goto hit',
                 'lt a hi13', 'lt endVA hi13'),
                ('SealIntersects', 'lo >= endVA', 'lo >= a', 'lt lo10 endVA', 'lt lo10 a'),
                ('SealOrigin', 'stop = leader + 2048\nscan:\nif slot >= stop goto full',
                 'stop = leader + 2064\nscan:\nif slot >= stop goto full',
                 '(plus leader (lit 0x800)) a endVA', '(plus leader (lit 0x810)) a endVA'),
                ('SealUnion', 'if lo >= a goto high', 'if hi >= a goto high', 'lt lo6 a', 'lt hi9 a'),
                ('SealUnion', 'if endVA < lo goto next', 'if a < lo goto next', 'lt endVA lo6', 'lt a lo6'),
                ('SealPublish', 'store64 slot endVA 8', 'store64 slot a 8',
                 'write64 slot (lit 0x8) endVA', 'write64 slot (lit 0x8) a'),
                ('SealProbe', 'if pos == limit', 'if a == limit', 'eq pos limit', 'eq a limit'),
                ('SealAdmit', 'x = load64 leader 48', 'x = load64 leader 56',
                 'leader14 (lit 0x30)', 'leader14 (lit 0x38)'),
                ('SealAdmit', 'n > 0xfffffffffffff000', 'n > 0xfffffffffffff001',
                 'lit 0xfffffffffffff000', 'lit 0xfffffffffffff001'),
                ('SealDiscard', 'p = p & 2', 'p = p & 1', 'band p12 (lit 0x2)', 'band p12 (lit 0x1)'),
            ):
                with self.subTest(law=law, old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Sealed.form', old, new), ('SealedFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Sealed [0-9a-f]{64}$',
                                             b'module Sealed ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
