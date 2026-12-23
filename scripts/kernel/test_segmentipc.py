"""Raw x86-64 SysV shared memory comparison and repinned proof controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest

from mutation_plan import plan_name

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
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>
#define GET(k,n,f) syscall(SYS_shmget,k,n,f)
#define AT(i,f) ((unsigned char *)syscall(SYS_shmat,i,0,f))
#define DT(a) syscall(SYS_shmdt,a)
#define RM(i) syscall(SYS_shmctl,i,IPC_RMID,0)
#define ERROR(op,e) ((op)==-1 && errno==(e))
#define CHECK(op) do { if (!(op)) { line=__LINE__; goto cleanup; } } while (0)
int main(void) {
    int key=0x54000000|getpid(), id=-1, other=-1, ro=-1, line=0, status=0;
    unsigned char *a, *b, *c;
    CHECK(ERROR(GET(IPC_PRIVATE,0,0600),EINVAL));
    CHECK(ERROR(DT((void*)0x600000000000UL),EINVAL));
    id=GET(key,4097,IPC_CREAT|IPC_EXCL|0600);
    CHECK(id>=0 && GET(key,0,0600)==id);
    CHECK(ERROR(GET(key,4098,0600),EINVAL));
    CHECK(ERROR(GET(key,1,IPC_CREAT|IPC_EXCL|0600),EEXIST));
    a=AT(id,0); b=AT(id,SHM_RDONLY);
    CHECK(a!=MAP_FAILED && b!=MAP_FAILED && a!=b && !a[0] && !b[4096]);
    a[0]=42; a[4096]=51;
    CHECK(b[0]==42 && b[4096]==51);
    CHECK(ERROR(DT(a+1),EINVAL) && ERROR(DT(a+4096),EINVAL));
    CHECK(RM(id)==0); id=-1;
    CHECK(ERROR(GET(key,1,0),ENOENT));
    other=GET(key,8192,IPC_CREAT|IPC_EXCL|0600);
    CHECK(other>=0);
    c=AT(other,0);
    CHECK(c!=MAP_FAILED && c[0]==0 && c[4096]==0 && b[0]==42);
    pid_t child=fork();
    CHECK(child>=0);
    if (!child) {
        a[4096]=99;
        _exit(DT(a)!=0 || b[4096]!=99);
    }
    CHECK(waitpid(child,&status,0)==child && status==0 && b[4096]==99);
    CHECK(DT(b)==0 && DT(a)==0 && ERROR(DT(a),EINVAL));
    CHECK(mmap(c+4096,4096,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_FIXED|MAP_ANONYMOUS,-1,0)==c+4096);
    c[4096]=83;
    /* Linux detaches fragments. The guest refuses broken extents.
       In either case the unrelated replacement must survive. */
    long rc=DT(c);
    CHECK((rc==0 || (rc==-1 && errno==EINVAL)) && c[4096]==83);
    CHECK(munmap(c,8192)==0 && RM(other)==0); other=-1;
    ro=GET(IPC_PRIVATE,4097,0400);
    CHECK(ro>=0 && AT(ro,0)==MAP_FAILED && errno==EACCES);
    c=AT(ro,SHM_RDONLY);
    CHECK(c!=MAP_FAILED && !c[0] && !c[4096] && DT(c)==0);
    CHECK(RM(ro)==0); ro=-1;
    puts("segmentipc ok");
cleanup:
    if (ro>=0) RM(ro);
    if (other>=0) RM(other);
    if (id>=0) RM(id);
    if (line) fprintf(stderr,"line %d errno %d\n",line,errno);
    return line!=0;
}
'''


class Shm(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'segmentipc'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((native.returncode, native.stdout), (0, b'segmentipc ok\n'), native.stderr)
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/segmentipc', binary, '--', '/segmentipc'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Shm', 'ShmFlow', 'ShmLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Shm.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            # Change both sides of the CPS equality. A fresh digest and a
            # matching flow must not suffice to certify a broken guard.
            for proc, before, after, old, new, expected in (
                ('segmentMatch','load64 p 16','load64 p 24','read64 p (lit 0x10)','read64 p (lit 0x18)','SegmentRecycle'),
                ('segmentMatch','load64 p 64','load64 p 56','read64 p (lit 0x40)','read64 p (lit 0x38)','SegmentRecycle'),
                ('segmentCall', 'Frame_rdi', 'Frame_rsi', '', '', 'ArchFlow_segmentCall'),
                ('segmentRights','mode & 128','mode & 64','0x80)','0x40)','SegmentAccess'),
                ('segmentRights','mode & 256','mode & 512','0x100)','0x200)','SegmentAccess'),
                ('segmentDrop_scan','off + 4096','off + 8192','0x1000','0x2000','SegmentExactDrop'),
                ('segmentDrop_scan','vmFree a n','vmFree a off','cvmFree a n','cvmFree a off','SegmentExactDrop'),
                ('segmentDrop_scan','got != want','got != data','eq got4 (plus data off)','eq got4 data','SegmentExactDrop'),
                ('segmentPage','slot < 0xffff800000000000','slot < 1','lt slot0 (lit 0xffff800000000000)','lt slot0 (lit 0x1)','SegmentLeaf'),
                ('segmentPage','bits & 0x000ffffffffff000','bits & 0x000fffffffffe000','0xffffffffff000','0xfffffffffe000','SegmentLeaf'),
            ):
                with self.subTest(proc=proc, change=after):
                    profile.write_text(pinned)
                    source = (HERE / 'Shm.form').read_text()
                    head, rest = source.split('proc ' + proc.split('_')[0] + ' ', 1)
                    body, tail = rest.split('\nend', 1)
                    self.assertEqual(body.count(before), 1)
                    (root / 'Shm.form').write_text(head + 'proc ' + proc.split('_')[0] + ' ' +
                        body.replace(before, after) + '\nend' + tail)
                    plan = (HERE / 'ShmFlow.form').read_text()
                    if old:
                        prefix = 'def ' + plan_name(pinned, proc) + ' '
                        self.assertEqual(plan.count(prefix), 1)
                        head, rest = plan.split(prefix, 1)
                        body, tail = rest.split('\n\n', 1)
                        self.assertIn(old, body)
                        plan = head + prefix + body.replace(old, new) + '\n\n' + tail
                    (root / 'ShmFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module Shm [0-9a-f]{64}$',
                                             'module Shm ' + digest[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {expected} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
