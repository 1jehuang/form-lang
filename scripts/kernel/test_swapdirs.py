"""Compare tree and mixed-type RENAME_EXCHANGE with native Linux."""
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
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(e) do { if (!(e)) { printf("failed line %d errno %d: %s\n", __LINE__, errno, #e); exit(1); } } while (0)
static int root;
static char base[4096];
static void move(const char *a, const char *b, int flags, int expected) {
    long rc=syscall(SYS_renameat2,root,a,root,b,flags);
    if (rc<0) rc=-errno;
    printf("%ld ",rc);
    CHECK(rc==expected);
}
static ino_t id(const char *p, mode_t type) {
    struct stat s;
    CHECK(!lstat(p,&s) && (s.st_mode&S_IFMT)==type);
    return s.st_ino;
}
static void absent(const char *p, int error) {
    struct stat s;
    CHECK(lstat(p,&s)==-1 && errno==error);
}
static ino_t put(const char *p, char c) {
    int fd=open(p,O_CREAT|O_EXCL|O_WRONLY,0600);
    CHECK(fd>=0 && write(fd,&c,1)==1 && !close(fd));
    return id(p,S_IFREG);
}
static void file(int dir, const char *p, ino_t ino, char value) {
    int fd=openat(dir,p,O_RDONLY|O_NOFOLLOW);
    struct stat s;
    char buf[2];
    CHECK(fd>=0 && !fstat(fd,&s) && S_ISREG(s.st_mode) && s.st_ino==ino);
    CHECK(read(fd,buf,sizeof buf)==1 && buf[0]==value && !close(fd));
}
static void directory(int fd, const char *p, ino_t ino) {
    struct stat s;
    CHECK(!fstat(fd,&s) && S_ISDIR(s.st_mode) && s.st_ino==ino);
    CHECK(id(p,S_IFDIR)==ino);
}
static void back(const char *suffix) {
    char buf[4096];
    CHECK(getcwd(buf,sizeof buf));
    size_t n=strlen(base);
    CHECK(!strncmp(buf,base,n) && !strcmp(buf+n,suffix));
    CHECK(!fchdir(root));
}
static void sym(const char *p, ino_t ino) {
    char buf[16];
    CHECK(id(p,S_IFLNK)==ino && readlink(p,buf,sizeof buf)==4 && !memcmp(buf,"gone",4));
}
int main(void) {
    root=open(".",O_RDONLY|O_DIRECTORY);
    CHECK(root>=0 && getcwd(base,sizeof base - 1));
    if (base[strlen(base)-1]!='/') strcat(base,"/");
    CHECK(!mkdir("a",0700) && !mkdir("a/sub",0700) && !mkdir("a/sub/deep",0700));
    CHECK(!mkdir("longdir",0700) && !mkdir("longdir/sub",0700) && !mkdir("ax",0700));
    int a=open("a",O_RDONLY|O_DIRECTORY), b=open("longdir",O_RDONLY|O_DIRECTORY);
    ino_t ai=id("a",S_IFDIR), bi=id("longdir",S_IFDIR), sub=id("a/sub",S_IFDIR);
    ino_t deep=id("a/sub/deep",S_IFDIR), bs=id("longdir/sub",S_IFDIR);
    ino_t x=put("a/sub/f",'X'), y=put("longdir/sub/f",'Y'), z=put("ax/f",'Z');
    ino_t u=put("a/sub/deep/u",'U'), v=put("longdir/v",'V');
    CHECK(ai!=bi && sub!=bs && x!=y && !link("a/sub/f","alias"));
    move("a","a",2,0);
    move("a","longdir",3,-EINVAL);
    move("a","a/sub/deep",2,-EINVAL);
    move("a/sub/deep","a",2,-EINVAL);
    directory(a,"a",ai); directory(b,"longdir",bi);
    file(root,"a/sub/f",x,'X'); file(root,"longdir/sub/f",y,'Y');
    // Only a change of parent needs write permission on the moved directory.
    CHECK(!chmod("a",0500));
    move("a","longdir",2,0); move("a","longdir",2,0);
    move("a","longdir/sub",2,-EACCES); move("longdir/sub","a",2,-EACCES);
    // Either unwritable parent blocks even an exchange of ordinary entries.
    move("a/sub","longdir/v",2,-EACCES); move("longdir/v","a/sub",2,-EACCES);
    CHECK(!chmod("a",0700));
    move("a/sub/deep","longdir/v",2,0);
    file(a,"sub/deep",v,'V'); file(b,"v/u",u,'U');
    move("a/sub/deep","longdir/v",2,0);
    CHECK(!chdir("a/sub/deep"));
    move("a","longdir",2,0);
    back("longdir/sub/deep");
    directory(a,"longdir",ai); directory(b,"a",bi);
    CHECK(id("longdir/sub",S_IFDIR)==sub && id("a/sub",S_IFDIR)==bs);
    CHECK(id("longdir/sub/deep",S_IFDIR)==deep);
    file(a,"sub/f",x,'X'); file(b,"sub/f",y,'Y');
    file(root,"longdir/sub/f",x,'X'); file(root,"a/sub/f",y,'Y');
    file(root,"longdir/sub/deep/u",u,'U'); file(root,"a/v",v,'V');
    absent("a/sub/deep",ENOENT); absent("longdir/v",ENOENT);
    CHECK(!symlink("gone","sym") && !link("sym","symalias"));
    ino_t s=id("sym",S_IFLNK);
    CHECK(!chdir("longdir/sub"));
    move("sym","longdir",2,0);
    back("sym/sub");
    sym("longdir",s); sym("symalias",s);
    directory(a,"sym",ai); file(a,"sub/f",x,'X');
    file(root,"sym/sub/deep/u",u,'U'); absent("longdir/sub",ENOENT);
    ino_t r=put("reg",'R');
    CHECK(!link("reg","other") && !chdir("sym"));
    move("sym","other",2,0);
    back("other");
    directory(a,"other",ai); directory(b,"a",bi);
    file(root,"reg",r,'R'); file(root,"sym",r,'R');
    file(root,"other/sub/f",x,'X'); file(root,"alias",x,'X');
    file(a,"sub/deep/u",u,'U'); file(b,"sub/f",y,'Y');
    absent("sym/sub",ENOTDIR); file(root,"ax/f",z,'Z');
    // Reuse vacated prefixes to expose hidden descendants in a flat namespace.
    CHECK(!unlink("sym") && !unlink("longdir") && !mkdir("sym",0700) && !mkdir("longdir",0700));
    absent("sym/sub",ENOENT); absent("longdir/sub",ENOENT);
    CHECK(!rmdir("sym") && !rmdir("longdir"));
    sym("symalias",s); file(root,"reg",r,'R'); file(root,"other/sub/deep/u",u,'U');
    puts("ok");
    return 0;
}
'''


class SwapDirs(unittest.TestCase):
    def native(self, source=PROBE):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)
        binary = self.cwd / 'swapdirs'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary], input=source.encode(),
                       cwd=self.cwd, check=True, timeout=30)
        return binary, subprocess.run([binary], cwd=self.cwd, capture_output=True, timeout=30)

    def reference(self):
        binary, result = self.native()
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'0 -22 -22 -22 0 0 -13 -13 -13 -13 0 0 0 0 0 ok\n'), result.stderr)
        return binary, result.stdout

    def test_linux_reference(self):
        self.reference()

    def test_wrong_contents(self):
        _, result = self.native(PROBE.replace('file(root,"other/sub/f",x,\'X\')',
                                              'file(root,"other/sub/f",x,\'Y\')'))
        self.assertEqual(result.returncode, 1)
        self.assertIn(b'buf[0]==value', result.stdout)

    def test_linux_abi(self):
        binary, native = self.reference()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/swapdirs', binary, '--', '/swapdirs'],
                                        cwd=self.cwd, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)


if __name__ == '__main__':
    unittest.main()
