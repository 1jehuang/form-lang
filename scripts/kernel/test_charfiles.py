"""Character device differential and coordinated repinned mutations."""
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
#include <poll.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
int main(void) {
    const char *paths[] = {"/dev/zero", "/dev/full", "/dev/random", "/dev/urandom", "/dev/null"};
    unsigned char b[4099];
    for (int i=0; i<5; i++) {
        int original = open(paths[i], O_RDWR | O_CLOEXEC);
        CHECK(original >= 0);
        int fd = dup(original);
        CHECK(fd >= 0 && !close(original));
        struct stat st;
        CHECK(!fstat(fd, &st) && S_ISCHR(st.st_mode));
        CHECK(ftruncate(fd, 3) == -1 && errno == EINVAL);
        CHECK(lseek(fd, 8, SEEK_SET) == 0 && lseek(fd, -1, SEEK_CUR) == 0);
        struct pollfd p = {fd, 0x145, 0};
        CHECK(poll(&p, 1, 0) == 1 && p.revents == (i==2 ? 0x41 : 0x145));
        CHECK(read(fd, b, 0) == 0);
        if (i<4) CHECK(syscall(SYS_read, fd, 1L, 32L) == -1 && errno == EFAULT);
        for (int j=0; j<2; j++) {
            memset(b, 77, sizeof b);
            int n = i<2 ? 4097 : 32;
            long r = j ? pread(fd, b+1, n, 37) : read(fd, b+1, n);
            CHECK(r == (i==4 ? 0 : n));
            CHECK(b[0]==77 && b[n+1]==77);
            if (i<2) for (int k=1; k<=n; k++) CHECK(b[k]==0);
        }
        if (i==1) {
            CHECK(write(fd,b,0)==-1 && errno==ENOSPC);
            CHECK(write(fd,b,1)==-1 && errno==ENOSPC);
            CHECK(pwrite(fd,b,1,37)==-1 && errno==ENOSPC);
        } else if (i==0 || i==4) {
            CHECK(write(fd,b,1)==1 && pwrite(fd,b,2,37)==2);
        }
        CHECK(!close(fd));
        CHECK(poll(&p,1,0)==1 && p.revents==POLLNVAL);
        CHECK(open(paths[i],O_DIRECTORY)==-1 && errno==ENOTDIR);
        CHECK(open(paths[i],O_CREAT|O_EXCL,0600)==-1 && errno==EEXIST);
        fd = open(paths[i],O_RDONLY);
        CHECK(fd>=0 && write(fd,b,1)==-1 && errno==EBADF && !close(fd));
    }
    puts("character devices ok");
    return 0;
}
'''


class CharFiles(unittest.TestCase):
    def workspace(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        return Path(tmp.name)

    def native(self):
        root = self.workspace()
        binary = root / 'charfiles'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=root, timeout=30)
        self.assertEqual(native, b'character devices ok\n')
        return binary, native

    def test_linux_abi(self):
        binary, native = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/charfiles', binary, '--', '/charfiles'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        root = self.workspace()
        for path in HERE.glob('*.form'):
            shutil.copyfile(path, root / path.name)
        profile = root / 'Architecture.form'
        pinned = profile.read_text()
        for module, flow, law, mutations in (
            ('Fd', 'FileIOFlow', 'CharGuardsChecked', [
                ('fullIO:\nif writing == 0 goto zeros\nerr = 0 -% 28', '28', '27',
                 'let full := eq writing z zeros (ret (wrap z (lit 0x1c)))', '0x1c', '0x1b'),
                ('tmp = call userOk buf count 1\nif tmp == 0 goto fault\ncall kZero buf count',
                 'count 1', 'count 0', 'let zeros := eq count z eof (eq writing z (valid buf count one',
                 'count one', 'count z'),
                ('tmp = call getEntropy buf count\nif tmp != 0 goto done', '!=', '==',
                 'eq got z (ret (wrap z (lit 0x5))) done', '(ret (wrap z (lit 0x5))) done',
                 'done (ret (wrap z (lit 0x5)))'),
            ]),
            ('Poll', 'PollFlow', 'CharReadyChecked', [
                ('if kind == 18 goto ready', '18', '29', 'eq kind (lit 0x12) ready', '0x12', '0x1d'),
            ]),
        ):
            def check():
                return subprocess.run([FORM, '--proof-frame', module+'.form', 'frame'],
                                      cwd=root, capture_output=True, timeout=600)

            for a, b, c, d, e, f in mutations:
                with self.subTest(mutation=a):
                    profile.write_text(pinned)
                    for name, anchor, before, after in ((module,a,b,c), (flow,d,e,f)):
                        path = root / (name+'.form')
                        source = (HERE / path.name).read_text()
                        self.assertEqual(source.count(anchor), 1)
                        path.write_text(source.replace(anchor, anchor.replace(before, after)))
                    stale = check()
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n', stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    profile.write_text(re.sub(f'(?m)^module {module} .*$',
                                              f'module {module} '+digest[1].decode(), pinned))
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertFalse((root / 'frame').exists())


if __name__ == '__main__':
    unittest.main()
