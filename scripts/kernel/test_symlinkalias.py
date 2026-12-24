"""Compare Linux hard links to symlinks with both Form Kernel backends."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { printf("failed %d: %s\n", __LINE__, #e); exit(1); } } while (0)
#define FAIL(e,err) CHECK((e)==-1 && errno==(err))

static ino_t inode(const char *p) {
    struct stat s;
    CHECK(!lstat(p,&s));
    return s.st_ino;
}
static void alias(int fd, const char *p, ino_t ino, unsigned count, const char *text) {
    struct stat s;
    struct statx x;
    char buf[32];
    size_t n=strlen(text);
    CHECK(!(p ? lstat(p,&s) : fstat(fd,&s)));
    CHECK(S_ISLNK(s.st_mode) && s.st_ino==ino && !s.st_rdev);
    CHECK(s.st_nlink==count);
    CHECK(!statx(fd,p?p:"",p?AT_SYMLINK_NOFOLLOW:AT_EMPTY_PATH,STATX_BASIC_STATS,&x));
    unsigned mask=STATX_TYPE|STATX_INO|STATX_NLINK;
    CHECK((x.stx_mask&mask)==mask && S_ISLNK(x.stx_mode));
    CHECK(x.stx_ino==ino && x.stx_nlink==count && !x.stx_rdev_major && !x.stx_rdev_minor);
    CHECK((p ? readlink(p,buf,sizeof buf) : readlinkat(fd,"",buf,sizeof buf))==(ssize_t)n);
    CHECK(!memcmp(buf,text,n));
}
#define NAME(p,i,n,t) alias(AT_FDCWD,p,i,n,t)
#define HELD(f,i,n,t) alias(f,NULL,i,n,t)
static ino_t create(const char *p) {
    int fd=open(p,O_CREAT|O_EXCL|O_WRONLY,0600);
    CHECK(fd>=0 && !close(fd));
    return inode(p);
}
static void target(const char *p, ino_t ino, unsigned count) {
    struct stat s;
    CHECK(!stat(p,&s) && S_ISREG(s.st_mode) && !s.st_rdev);
    CHECK(s.st_ino==ino && s.st_nlink==count);
}
int main(void) {
    struct stat s;
    CHECK(!mkdir("a",0700) && !mkdir("b",0700));
    int a=open("a",O_DIRECTORY), b=open("b",O_DIRECTORY);
    CHECK(a>=0 && b>=0 && !symlink("missing","a/d"));
    ino_t d=inode("a/d");
    int dangling=open("a/d",O_PATH|O_NOFOLLOW);
    CHECK(dangling>=0 && !link("a/d","b/d"));
    FAIL(linkat(a,"d",b,"bad",AT_SYMLINK_FOLLOW),ENOENT);
    FAIL(lstat("b/bad",&s),ENOENT);
    FAIL(link("a/d","b/d"),EEXIST);
    FAIL(stat("b/d",&s),ENOENT);
    NAME("a/d",d,2,"missing"); NAME("b/d",d,2,"missing");
    CHECK(!unlink("a/d") && !unlink("b/d"));
    HELD(dangling,d,0,"missing");

    ino_t x=create("a/file"), y=create("b/file");
    CHECK(x!=y && !symlink("file","a/s"));
    ino_t i=inode("a/s");
    int first=open("a/s",O_PATH|O_NOFOLLOW);
    CHECK(first>=0 && i!=x && i!=y && i!=d);
    HELD(first,i,1,"file");
    CHECK(!link("a/s","b/s"));
    int second=open("b/s",O_PATH|O_NOFOLLOW);
    CHECK(second>=0 && !linkat(a,"s",a,"copy",0));
    CHECK(!linkat(b,"s",a,"follow",AT_SYMLINK_FOLLOW));
    FAIL(linkat(a,"s",b,"s",AT_SYMLINK_FOLLOW),EEXIST);
    FAIL(linkat(a,"s",b,"bad",AT_SYMLINK_NOFOLLOW),EINVAL);
    NAME("a/s",i,3,"file"); NAME("b/s",i,3,"file"); NAME("a/copy",i,3,"file");
    HELD(first,i,3,"file"); HELD(second,i,3,"file");
    target("a/s",x,1); target("b/s",y,2);
    CHECK(inode("a/follow")==y); target("a/follow",y,2);
    CHECK(!unlink("a/s"));
    FAIL(lstat("a/s",&s),ENOENT);
    HELD(first,i,2,"file");
    CHECK(!linkat(b,"s",a,"next",0));
    NAME("a/next",i,3,"file"); target("a/next",x,1);
    CHECK(!unlink("b/s") && !unlink("a/copy"));
    HELD(second,i,1,"file");
    CHECK(!link("a/next","b/last") && !unlink("a/next"));
    NAME("b/last",i,1,"file"); target("b/last",y,2);
    CHECK(!unlink("b/last"));
    FAIL(lstat("b/last",&s),ENOENT);
    HELD(first,i,0,"file"); HELD(second,i,0,"file");
    target("a/file",x,1); target("b/file",y,2);
    puts("symlink aliases ok");
    return 0;
}
'''


class SymlinkAlias(unittest.TestCase):
    def native(self, source=PROBE):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        binary = Path(temp.name) / 'symlinkalias'
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-x', 'c', '-', '-o', binary],
                       input=source.encode(), cwd=temp.name, check=True, timeout=30)
        return binary, subprocess.run([binary], cwd=temp.name, capture_output=True, timeout=30)

    def reference(self):
        binary, result = self.native()
        self.assertEqual((result.returncode, result.stdout), (0, b'symlink aliases ok\n'), result.stderr)
        return binary, result

    def test_linux_reference(self):
        self.reference()

    def test_wrong_detached_count(self):
        _, result = self.native(PROBE.replace('HELD(first,i,0', 'HELD(first,i,1'))
        line = PROBE[:PROBE.index('CHECK(s.st_nlink==count)')].count('\n') + 1
        self.assertEqual((result.returncode, result.stdout),
                         (1, f'failed {line}: s.st_nlink==count\n'.encode()), result.stderr)

    def test_linux_abi(self):
        binary, native = self.reference()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/symlinkalias', binary, '--', '/symlinkalias'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (native.returncode, b'Form Kernel: x86_64\n' + native.stdout +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
