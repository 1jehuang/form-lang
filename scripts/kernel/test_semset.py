"""Raw x86-64 SysV semaphore comparison and repinned proof controls."""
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
#include <sys/sem.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>
#define GET(k,n,f) syscall(SYS_semget,k,n,f)
#define CTL(i,n,c,v) syscall(SYS_semctl,i,n,c,v)
#define OP(s,n) syscall(SYS_semop,id,s,n)
#define TIMED(s,n,t) syscall(SYS_semtimedop,id,s,n,t)
#define ERROR(call,e) ((call)==-1 && errno==(e))
#define CHECK(test) do { if (!(test)) { line=__LINE__; goto cleanup; } } while(0)
int main(void) {
    int id=-1, ro=-1, line=0, status=0;
    int key=0x45000000 | getpid();
    struct timespec zero={0,0}, delay={0,10000000}, limit={3,0}, invalid={0,1000000000};
    struct sembuf tx[]={{0,2,0},{1,-1,IPC_NOWAIT}};
    struct sembuf take={0,-1,0}, post={0,1,0}, empty={0,0,IPC_NOWAIT};
    struct sembuf many[500]={{0}};
    CHECK(ERROR(GET(IPC_PRIVATE,0,0600),EINVAL));
    id=GET(key,2,IPC_CREAT|IPC_EXCL|0600);
    CHECK(id>=0);
    CHECK(GET(key,0,0600)==id);
    CHECK(ERROR(GET(key,3,0600),EINVAL));
    CHECK(ERROR(GET(key,2,IPC_CREAT|IPC_EXCL|0600),EEXIST));
    CHECK(CTL(id,0,GETVAL,0)==0 && OP(many,500)==0);
    CHECK(ERROR(OP(many,501),E2BIG));
    CHECK(ERROR(OP(&post,0),EINVAL));
    CHECK(ERROR(OP((void*)1,1),EFAULT));
    CHECK(ERROR(TIMED(&take,1,(void*)1),EFAULT));
    CHECK(ERROR(TIMED(&take,1,&invalid),EINVAL));
    CHECK(ERROR(TIMED(&take,1,&zero),EAGAIN));
    CHECK(ERROR(TIMED(&take,1,&delay),EAGAIN));
    CHECK(ERROR(CTL(id,2,GETVAL,0),EINVAL));
    CHECK(ERROR(CTL(id,0,SETVAL,-1),ERANGE));
    CHECK(ERROR(CTL(id,0,SETVAL,32768),ERANGE));
    CHECK(ERROR(OP(tx,2),EAGAIN) && CTL(id,0,GETVAL,0)==0);
    tx[1].sem_num=2;
    CHECK(ERROR(OP(tx,2),EFBIG) && CTL(id,0,GETVAL,0)==0);
    tx[1].sem_num=0;
    CHECK(OP(tx,2)==0 && CTL(id,0,GETVAL,0)==1);
    CHECK(ERROR(OP(&empty,1),EAGAIN));
    CHECK(CTL(id,1,SETVAL,32767)==0);
    tx[1]=(struct sembuf){1,1,0};
    CHECK(ERROR(OP(tx,2),ERANGE) && CTL(id,0,GETVAL,0)==1);
    CHECK(CTL(id,1,GETVAL,0)==32767);
    CHECK(TIMED(&take,1,&zero)==0 && OP(&empty,1)==0);
    ro=GET(IPC_PRIVATE,1,0400);
    CHECK(ro>=0 && CTL(ro,0,GETVAL,0)==0);
    CHECK(ERROR(CTL(ro,0,SETVAL,1),EACCES));
    CHECK(ERROR(syscall(SYS_semop,ro,&post,1),EACCES));
    CHECK(syscall(SYS_semop,ro,&empty,1)==0);
    CHECK(CTL(ro,0,IPC_RMID,0)==0);
    ro=-1;
    pid_t child=fork();
    CHECK(child>=0);
    if (!child) {
        if (syscall(SYS_nanosleep,&delay,NULL) || GET(key,0,0)!=id || OP(&post,1)) _exit(1);
        _exit(0);
    }
    long result=TIMED(&take,1,&limit);
    CHECK(waitpid(child,&status,0)==child && status==0 && result==0);
    CHECK(CTL(id,0,GETVAL,0)==0 && CTL(id,0,IPC_RMID,0)==0);
    int stale=id;
    id=-1;
    CHECK(ERROR(CTL(stale,0,GETVAL,0),EINVAL));
    CHECK(ERROR(GET(key,0,0),ENOENT));
cleanup:
    if (ro>=0) CTL(ro,0,IPC_RMID,0);
    if (id>=0) CTL(id,0,IPC_RMID,0);
    if (line) { printf("failed line %d errno %d\n",line,errno); return 1; }
    puts("semset ok");
    return 0;
}
'''


class Semaphore(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'semset'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([binary], cwd=tmp.name, capture_output=True, timeout=10)
        self.assertEqual((native.returncode, native.stdout), (0, b'semset ok\n'), native.stderr)
        return binary, native.stdout

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/semset', binary, '--', '/semset'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Semaphore', 'SemaphoreFlow', 'SemaphoreLaw', 'Words', 'Frame'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_text()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Semaphore.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            # The v2 closure pins space declarations, but the CPS term only carries the base.
            self.assertIn(f'space semBuffers {256 * 8}', (root / 'Semaphore.form').read_text().splitlines())
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            # Change both sides of the CPS equality. A fresh digest and a
            # matching flow must not suffice to certify a broken guard.
            for proc, before, after, old, new, expected in (
                ('semCall', 'Frame_r10', 'Frame_r8', '', '', 'ArchFlow_semCall'),
                ('semSnapshot', 'count > 500', 'count > 501', '0x1f4', '0x1f5', 'SemBoundedCopy'),
                ('semSnapshot', 'userOk ops bytes', 'userOk buf bytes', 'cuserOk ops',
                 'cuserOk buf', 'SemBoundedCopy'),
                ('semAttempt', 'v != 0 goto done', 'v != 1 goto done', 'eq v5 (lit 0x0)',
                 'eq v5 (lit 0x1)', 'SemAdmission'),
                ('semApply_scan', 'cell >= 32', 'cell >= 33', '0x20', '0x21', 'SemTransaction'),
                ('semApply_scan', 'v > 32767', 'v > 32768', '0x7fff', '0x8000', 'SemTransaction'),
                ('semApply_scan', 'count == 0', 'count == 1', 'eq count (lit 0x0)',
                 'eq count (lit 0x1)', 'SemTransaction'),
                ('semApply_scan', 'kCopy p stage 64', 'kCopy p stage 63', '0x40', '0x3f', 'SemTransaction'),
                ('semGet', 'count > 32', 'count > 33', '0x20', '0x21', 'SemSetLimit'),
                ('semBuffer', 'slot >= 256', 'slot >= 255', '', '', 'ArchFlow_semBuffer'),
                ('semBuffer', 'slot = slot * 8', 'slot = slot * 16', '0x8)', '0x10)', 'SemBufferLimit'),
                ('semBuffer', 'slot >= 256', 'slot >= 257', '0x100', '0x101', 'SemBufferLimit'),
                ('semCtl', 'mode & 128', 'mode & 256', '0x80)', '0x100)', 'SemControl'),
                ('semAccess_scan', 'need = 128', 'need = 256', '0x80)', '0x100)', 'SemPermission'),
            ):
                with self.subTest(proc=proc, change=after):
                    profile.write_text(pinned)
                    source = (HERE / 'Semaphore.form').read_text()
                    head, rest = source.split('proc ' + proc.split('_')[0] + ' ', 1)
                    body, tail = rest.split('\nend', 1)
                    self.assertEqual(body.count(before), 1)
                    (root / 'Semaphore.form').write_text(head + 'proc ' + proc.split('_')[0] + ' ' +
                        body.replace(before, after) + '\nend' + tail)
                    plan = (HERE / 'SemaphoreFlow.form').read_text()
                    if old:
                        prefix = 'def ' + plan_name(pinned, proc) + ' '
                        self.assertEqual(plan.count(prefix), 1)
                        head, rest = plan.split(prefix, 1)
                        body, tail = rest.split('\n\n', 1)
                        self.assertIn(old, body)
                        plan = head + prefix + body.replace(old, new) + '\n\n' + tail
                    (root / 'SemaphoreFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module Semaphore [0-9a-f]{64}$',
                                             'module Semaphore ' + digest[1].decode(), pinned)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {expected} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
