"""Memory seal guard differential and paired source/flow mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'


KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <sys/mman.h>
#include <unistd.h>
#include <stdio.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define DENY(x,e) do { errno=0; CHECK((x)==-1 && errno==(e)); } while (0)
int main(int argc, char **argv) {
    const long page=4096, span=3*page, rw=PROT_READ|PROT_WRITE;
    const int anon=MAP_PRIVATE|MAP_ANONYMOUS;
    char *a=mmap(NULL,5*page,rw,anon,-1,0);
    CHECK(a!=MAP_FAILED);
    char *mid=a+page, *w=a+4*page;
    a[0]=11; mid[0]=22; a[2*page]=33; w[0]=44;
    CHECK(!syscall(329,a,page,rw,0x1234567800000000UL));
    CHECK(!syscall(329,mid,page,PROT_READ,0x12345678ffffffffUL));
    DENY(syscall(329,a,page,rw,0xfffffffeUL),EINVAL);
    if (syscall(462,mid,1,0)) {
        if (argc==1 && errno==ENOSYS) return 77;
        return __LINE__;
    }
    CHECK(!syscall(462,w,page,0));
    DENY(syscall(329,a,span,rw,0),EPERM);
    DENY(mprotect(a,span,rw),EPERM);
    DENY(munmap(a,span),EPERM);
    CHECK(mmap(a,span,rw,anon|MAP_FIXED,-1,0)==MAP_FAILED && errno==EPERM);
    CHECK(mmap(a,span,rw,anon|MAP_FIXED_NOREPLACE,-1,0)==MAP_FAILED && errno==EEXIST);
    DENY(madvise(a,span,MADV_DONTNEED),EPERM);
    CHECK(mid[0]==22 && a[2*page]==33);
    CHECK(!madvise(w,page,MADV_DONTNEED) && w[0]==0);
    CHECK(!mprotect(a,page,PROT_READ));
    CHECK(!munmap(a,page));
    CHECK(mmap(a,page,rw,anon|MAP_FIXED,-1,0)==a);
    /* A seal beyond the ordinary edit cap must veto the entire release. */
    const size_t wide = 0x80000000UL + page;
    char *base = mmap(NULL,wide,PROT_NONE,anon|MAP_NORESERVE,-1,0);
    CHECK(base!=MAP_FAILED);
    CHECK(!mprotect(base,page,rw));
    base[0]=55;
    CHECK(!syscall(462,base+wide-page,page,0));
    DENY(munmap(base,wide),EPERM);
    CHECK(base[0]==55);
    puts("vma guards ok");
    return 0;
}
"""
class VmaGuards(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'vmaguards'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def test_native(self):
        result = subprocess.run([self.probe()], capture_output=True, timeout=30)
        if result.returncode == 77:
            self.skipTest("mseal unavailable")
        self.assertEqual((result.returncode, result.stdout), (0, b'vma guards ok\n'))

    def test_guest(self):
        binary = self.probe()
        native = b'vma guards ok\n'
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/vmaguards', binary, '--', '/vmaguards', 'strict'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


    def test_repinned_guards(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Memory', 'Frame', 'HeapFlow', 'MapFlow', 'VmaGuardLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Memory.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for plan, law, old, new, guard, change in (
                ('MapFlow', 'mapPrefixChecked', 'if t != 0x22 goto oom',
                 'if t != 0x21 goto oom', '(lit 0x22) sparse oom', '(lit 0x21) sparse oom'),
                ('MapFlow', 'checkedGuardRange', 'if a >= MEM_TOP goto oom\nif n > MEM_RESERVE',
                 'if a >= MEM_TOP goto oom\nif n > MEM_LIMIT',
                 'lt (lit 0x400000000) len oom bounded', 'lt (lit 0x40000000) len oom bounded'),
                ('MapFlow', 'mapPrefixChecked', 'if n > MEM_RESERVE goto oom\nt = flags',
                 'if n > MEM_SPAN goto oom\nt = flags', '0x400000000) len oom (eq (band flags',
                 '0x80000000) len oom (eq (band flags'),
                ('MapFlow', 'mapPrefixChecked', 'if n <= MEM_SPAN goto extent',
                 'if n <= MEM_RESERVE goto extent', '0x80000000) len (eq prot z extent',
                 '0x400000000) len (eq prot z extent'),
                ('MapFlow', 'mapPrefixChecked', 'if prot != 0 goto oom', 'if prot != 1 goto oom',
                 'eq prot z extent oom', 'eq prot (lit 0x1) extent oom'),
                ('MapFlow', 'checkedGuardRange', 'if n > t goto oom', 'if n > MEM_TOP goto oom',
                 'lt (sat top a) n oom', 'lt top n oom'),
                ('MapFlow', 'checkedGuardRange', 'if nr == 11 goto release', 'if nr == 10 goto release',
                 'eq nr (lit 0xb) release', 'eq nr (lit 0xa) release'),
                ('MapFlow', 'checkedGuardRange', 'if n > MEM_SPAN goto oom',
                 'if n > MEM_RESERVE goto oom', '0x80000000) n oom (eq nr', '0x400000000) n oom (eq nr'),
                ('MapFlow', 'checkedGuardRange', 'check:\nif t == 0 goto oom', 'check:\nif t != 0 goto oom',
                 'eq ok z oom (ret z)', 'eq ok z (ret z) oom'),
                ('HeapFlow', 'checkedGuardBreak', 'vmaLocked b n', 'vmaLocked a n',
                 'locked b (sat a b)', 'locked a (sat a b)'),
                ('MapFlow', 'mapPrefixChecked', 'overwrite:\nt = call vmaLocked a n',
                 'overwrite:\nt = call vmaLocked a 4096', 'locked hint n', 'locked hint (lit 0x1000)'),
                ('MapFlow', 'checkedGuardRange', 'vmaDiscard a n', 'vmaDiscard a 4096',
                 'guard forbidden (discard a n (fun (v : V) => ret v))',
                 'forbidden a (lit 0x1000) (fun (busy : V) => eq busy z '
                 '(discard a n (fun (v : V) => ret v)) (ret (wrap z (lit 0x1))))'),
                ('MapFlow', 'checkedGuardRange', 'if t != 0 goto sealed\nt = call vmFree',
                 'if t == 0 goto sealed\nt = call vmFree', 'guard locked (freePages a n checkResult)',
                 'locked a n (fun (busy : V) => eq busy z (ret (wrap z (lit 0x1))) (freePages a n checkResult))'),
                ('MapFlow', 'checkedGuardRange', 'vmaLocked a n\nif t != 0 goto sealed\nt = call vmProtect',
                 'vmaDiscard a n\nif t != 0 goto sealed\nt = call vmProtect',
                 'guard locked (protect', 'guard forbidden (protect'),
                ('MapFlow', 'checkedGuardDispatch', 't = t & 0xffffffff', 't = t & 0xff',
                 'band arg (lit 0xffffffff)', 'band arg (lit 0xff)'),
            ):
                with self.subTest(old=old):
                    profile.write_bytes(pinned)
                    for name in ('HeapFlow.form', 'MapFlow.form'):
                        shutil.copyfile(HERE / name, root / name)
                    for name, before, after in (('Memory.form', old, new), (plan + '.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Memory [0-9a-f]{64}$',
                                             b'module Memory ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {law} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
