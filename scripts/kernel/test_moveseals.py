"""Raw x86-64 mseal / mremap / shmdt comparison and repinned proof controls."""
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
#include <errno.h>
#include <stdio.h>
#include <sys/mman.h>
#include <sys/shm.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { perror(#x); return __LINE__; } } while (0)
#define PAGE 4096
#define LEN (3*PAGE)
#define MAP() mmap(NULL,LEN,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0)
#define SEAL(p) syscall(462,(p)+PAGE,1UL,0UL)
int main(void) {
    unsigned char *src=MAP(), *dst=MAP(), *other=MAP();
    CHECK(src!=MAP_FAILED && dst!=MAP_FAILED && other!=MAP_FAILED);
    src[0]=11; src[2*PAGE]=12; dst[PAGE]=13; other[0]=14;
    CHECK(SEAL(src)==0 && SEAL(dst)==0);
    CHECK(mremap(src,LEN-1,PAGE,0)==MAP_FAILED && errno==EPERM);
    CHECK(src[0]==11 && src[2*PAGE]==12);
    CHECK(mremap(other,LEN,LEN-1,MREMAP_FIXED|MREMAP_MAYMOVE,dst)==MAP_FAILED && errno==EPERM);
    CHECK(dst[PAGE]==13 && other[0]==14);
    CHECK(mremap(other,LEN,PAGE,0)==other);
    int id=shmget(IPC_PRIVATE,LEN,IPC_CREAT|0600);
    CHECK(id>=0);
    unsigned char *a=shmat(id,NULL,0), *b=shmat(id,NULL,0);
    CHECK(shmctl(id,IPC_RMID,NULL)==0);
    CHECK(a!=(void *)-1 && b!=(void *)-1);
    a[0]=15; a[2*PAGE]=16;
    CHECK(SEAL(a)==0);
    CHECK(shmdt(b)==0);
    /* Linux can detach the unsealed fragments and silently skip the
       protected VMA. Form deliberately refuses the whole operation. */
    errno=0;
    int rc=shmdt(a);
    if (rc==0) {
        unsigned char vec;
        CHECK(mincore(a+PAGE,PAGE,&vec)==0);
        puts("linux detach");
    } else {
        CHECK(rc==-1 && errno==EPERM);
        CHECK(a[0]==15 && a[2*PAGE]==16);
        puts("atomic refusal");
    }
    puts("moveseals ok");
    return 0;
}
'''


class MoveSeals(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'moveseals'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual(native.returncode, 0, native.stderr)
        self.assertIn(native.stdout, (b'linux detach\nmoveseals ok\n',
                                      b'atomic refusal\nmoveseals ok\n'))
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/moveseals', binary, '--', '/moveseals'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native.replace(
                                     b'linux detach', b'atomic refusal') +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        cases = (
            ('Move', 'vmaLocked src old', 'vmaLocked src size',
             'locked src old', 'locked src size', 'MoveSourceSeal'),
            ('Move', 'vmaLocked dst size', 'vmaLocked dst old',
             'locked dst size', 'locked dst old', 'MoveFixedSeal'),
            ('Shm', 'vmaLocked a n', 'vmaLocked a off',
             'locked a n', 'locked a off', 'SegmentExactDrop'),
        )
        for module, src, wrong, plan, broken, law in cases:
            with self.subTest(law=law), tempfile.TemporaryDirectory(
                    dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
                root = Path(tmp)
                for name in ('Architecture', module, module+'Flow', module+'Law',
                             'Words', 'Frame', 'Pte', 'PageMasks'):
                    shutil.copyfile(HERE / (name+'.form'), root / (name+'.form'))
                frame = root / 'frame'

                def check():
                    return subprocess.run([FORM, '--proof-frame', module+'.form', frame],
                                          cwd=root, capture_output=True, timeout=30)

                valid = check()
                self.assertEqual(valid.returncode, 0, valid.stderr)
                good = frame.read_bytes()
                for suffix, before, after in (('', src, wrong), ('Flow', plan, broken)):
                    path = root / (module+suffix+'.form')
                    original = path.read_text()
                    self.assertEqual(original.count(before), 1)
                    path.write_text(original.replace(before, after))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                profile = root / 'Architecture.form'
                updated, count = re.subn(r'(?m)^module '+module+r' [0-9a-f]{64}$',
                                         'module '+module+' '+digest[1].decode(), profile.read_text())
                self.assertEqual(count, 1)
                profile.write_text(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
