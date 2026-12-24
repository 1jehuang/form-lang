"""Unprivileged open_tree and open_tree_attr ABI and coordinated proof mutations."""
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
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { printf("fail %d %d\n", __LINE__, errno); return 1; } } while (0)
#define ERR(c,e) CHECK((c) == -1 && errno == (e))
#include <fcntl.h>
#include <sys/stat.h>
#define TREE(d,p,f) syscall(op,(long)(d),p,(long)(f),0L,0L)
#define ATTR(p,f,a,s) syscall(467,-100L,p,(long)(f),(long)(a),(long)(s))
int main(void) {
    struct stat st, ref;
    char buf;
    CHECK(!mkdir("sub",0700));
    int fd = open("sub/item", O_CREAT|O_RDWR|O_EXCL,0600);
    CHECK(fd >= 0 && write(fd,"abc",3)==3 && !fstat(fd,&ref));
    CHECK(!symlink("item","sub/link"));
    for (int op=428; op<=467; op+=39) {
        int d = TREE(AT_FDCWD,"sub",O_CLOEXEC|AT_NO_AUTOMOUNT);
        CHECK(d>=0 && fcntl(d,F_GETFD)==FD_CLOEXEC && fcntl(d,F_GETFL)==O_PATH);
        CHECK(!fstat(d,&st) && S_ISDIR(st.st_mode));
        int f = TREE(d,"item",0);
        CHECK(f>=0 && fcntl(f,F_GETFD)==0 && fcntl(f,F_GETFL)==O_PATH);
        CHECK(!fstat(f,&st) && S_ISREG(st.st_mode) && st.st_ino==ref.st_ino && st.st_size==3);
        ERR(read(f,&buf,1),EBADF);
        ERR(write(f,"x",1),EBADF);
        ERR(TREE(f,"item",0),ENOTDIR);
        ERR(TREE(-1,"item",0),EBADF);
        ERR(TREE(d,"absent",0),ENOENT);
        ERR(TREE(d,"",0),ENOENT);
        ERR(TREE(-1,"",AT_EMPTY_PATH),EBADF);
        ERR(TREE(d,NULL,AT_EMPTY_PATH),EFAULT);
        ERR(TREE(-1,(void*)1,0),EFAULT);
        ERR(TREE(d,NULL,0x400),EINVAL);
        ERR(TREE(d,NULL,0x8000),EINVAL);
        ERR(TREE(d,NULL,3),EINVAL);
        ERR(TREE(d,NULL,1),EPERM);
        ERR(TREE(d,NULL,2),EPERM);
        int l = TREE(d,"link",AT_SYMLINK_NOFOLLOW);
        CHECK(l>=0 && !fstat(l,&st) && S_ISLNK(st.st_mode) && fcntl(l,F_GETFL)==O_PATH);
        CHECK(!close(l));
        l = TREE(d,"link",0);
        CHECK(l>=0 && !fstat(l,&st) && st.st_ino==ref.st_ino && !close(l));
        int a = TREE(fd,"",AT_EMPTY_PATH);
        CHECK(a>=0 && fcntl(a,F_GETFL)==O_PATH && !fstat(a,&st) && st.st_ino==ref.st_ino);
        CHECK(!close(a) && !close(f) && !close(d));
        a = TREE(AT_FDCWD,"",AT_EMPTY_PATH);
        CHECK(a>=0 && !fstat(a,&st) && S_ISDIR(st.st_mode) && !close(a));
    }
    int slot = dup(fd);
    CHECK(slot>=0 && !close(slot));
    ERR(ATTR(NULL,1,0,32),EINVAL);
    ERR(ATTR("absent",0,1,1),ENOENT);
    ERR(ATTR("sub",0,1,31),EINVAL);
    ERR(ATTR("sub",0,1,4097),E2BIG);
    ERR(ATTR("sub",0,1,32),EPERM);
    CHECK(dup(fd)==slot && !close(slot));
    CHECK(!unlink("sub/item"));
    int op=428, held=TREE(fd,"",AT_EMPTY_PATH);
    CHECK(held>=0 && !close(fd) && !fstat(held,&st) && st.st_ino==ref.st_ino && st.st_size==3);
    CHECK(!close(held));
    puts("treeopen");
    return 0;
}
'''
class TreeOpen(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name)

    def native(self):
        binary = self.cwd / 'treeopen'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), cwd=self.cwd, check=True, timeout=30)
        result = subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=8)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'treeopen\n'), result.stderr)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/treeopen', binary, '--', '/treeopen'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_admission(self):
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, self.cwd / path.name)
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.cwd / 'frame'
        cases = (
            ('0xfff766fc', '0xfff766f8', '0xfff766fc', '0xfff766f8'),
            ('flags | 0x200000', 'flags | 0x0', 'lit 0x200000', 'lit 0x0'),
            ('if attr == 0 goto publish', 'if attr == 1 goto publish', 'eq attr z', 'eq attr (lit 0x1)'),
            ('0xfffffffffffff001', '0xfffffffffffff002', '0xfffffffffffff001', '0xfffffffffffff002'),
        )
        module = flow = 'TreeOpen'
        segment, law = 'treeCall', 'TreeAdmissionChecked'
        for before, after, old, new in cases:
            source = self.cwd / (module + '.form')
            plan = self.cwd / (flow + 'Flow.form')
            code, model = source.read_text(), plan.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', source.name, frame],
                                      cwd=self.cwd, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            self.assertEqual(code.count(before), 1)
            self.assertEqual(model.count(old), 1)
            source.write_text(code.replace(before, after))
            for coordinated in (False, True):
                with self.subTest(before=before, coordinated=coordinated):
                    if coordinated:
                        plan.write_text(model.replace(old, new))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: '
                                          rb'([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    tag = b'module ' + module.encode() + b' '
                    updated, n = re.subn(rb'(?m)^' + tag + rb'[0-9a-f]{64}$', tag + digest[1], pinned)
                    self.assertEqual(n, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    target = law if coordinated else 'ArchFlow_' + segment
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {target} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)
            profile.write_bytes(pinned)
            source.write_text(code)
            plan.write_text(model)


if __name__ == '__main__':
    unittest.main()
