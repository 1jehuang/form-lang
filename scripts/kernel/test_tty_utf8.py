"""Linux Unix98 line discipline differential and paired repinning controls."""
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
#include <fcntl.h>
#include <pty.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <termios.h>
#include <unistd.h>
#define CHECK(x) do { if (!(x)) { fprintf(stderr,"tty line %d\n",__LINE__); return 1; } } while(0)
#define SEND(fd,s) CHECK(write(fd,s,sizeof(s)-1)==sizeof(s)-1)
#define GET(fd,s) CHECK(receive(fd,s,sizeof(s)-1))
static int receive(int fd, const char *s, size_t n) {
    char b[256];
    while(n) {
        ssize_t got=read(fd,b,n>sizeof b?sizeof b:n);
        if(got<=0 || memcmp(b,s,got)) return 0;
        s+=got; n-=got;
    }
    return 1;
}
#include <errno.h>
#include <sys/ioctl.h>
int main(int argc, char **argv) {
    char path[128], b[4095]; struct termios t;
    int m=posix_openpt(O_RDWR|O_NOCTTY);
    CHECK(m>=0 && !grantpt(m) && !unlockpt(m) && !ptsname_r(m,path,sizeof path));
    int s=open(path,O_RDWR|O_NOCTTY);
    CHECK(s>=0 && !tcgetattr(s,&t));
    t.c_iflag = IUTF8;
    t.c_lflag &= ~ECHO;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    CHECK(!tcgetattr(s,&t) && t.c_iflag == IUTF8);
    /* Move head to 4095 before splitting a character across the wrap. */
    memset(b,'a',sizeof b); b[4094]='\n';
    CHECK(write(m,b,sizeof b)==sizeof b && receive(s,b,sizeof b));
    SEND(m,"\360\237"); SEND(m,"\230\200\177!\n"); GET(s,"!\n");
    t.c_lflag |= ECHO | ECHOE;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"x\303\251\177y\n"); GET(s,"xy\n"); GET(m,"x\303\251\b \by\r\n");
    SEND(m,"ok\n\200\201\177!\n"); GET(s,"ok\n"); GET(s,"\200\201!\n");
    GET(m,"ok\r\n\200\201!\r\n");
    SEND(m,"A\200\177B\342\202\177\n"); GET(s,"B\n");
    GET(m,"A\200\b \bB\342\202\b \b\r\n");
    SEND(m,"a\303\251\025!\n"); GET(s,"!\n"); GET(m,"a\303\251\b \b\b \b!\r\n");
    t.c_lflag &= ~ECHOE;
    t.c_cc[VERASE] = '\b';
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"\303\251\b!\n"); GET(s,"!\n"); GET(m,"\303\251^H!\r\n");
    t.c_cc[VERASE] = 127;
    t.c_lflag |= ECHOE;
    t.c_iflag = 0;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"\303\251\177!\n"); GET(s,"\303!\n"); GET(m,"\303\251\b \b!\r\n");
    cfmakeraw(&t); t.c_iflag = IUTF8;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"\303\251\177"); GET(s,"\303\251\177");
    if (argc > 1) {
        /* Guest intentionally refuses parity marking, even with IUTF8. */
        t.c_iflag |= PARMRK;
        CHECK(ioctl(s,TCSETS,&t)==-1 && errno==EOPNOTSUPP);
        CHECK(!tcgetattr(s,&t) && t.c_iflag == IUTF8);
    }
    puts("tty utf8");
    return 0;
}
'''

class TtyUnicode(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ttyutf8'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=10)
        self.assertEqual(native, b'tty utf8\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttyutf8', binary, '--', '/ttyutf8', 'guest'],
                                        cwd=binary.parent, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=60)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned_guards(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'TtyWrite', 'TtyWriteFlow', 'TtyWriteLaw', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'TtyWrite.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for before, after, term, mutation, declaration in (
                ('c = x & 0x45e0', 'c = x & 0x5e0', 'band x (lit 0x45e0)',
                 'band x (lit 0x5e0)', 'TtyWriteMaskChecked'),
                ('pos <= base goto orphan', 'pos <= 0 goto orphan',
                 'lt base pos (', 'lt (lit 0x0) pos (', 'TtyEraseChecked'),
                ('pos = pos - 1', 'pos = pos - 2', 'sat pos (lit 0x1)',
                 'sat pos (lit 0x2)', 'TtyEraseChecked'),
                ('x = x & 192', 'x = x & 224', 'band byte (lit 0xc0)',
                 'band byte (lit 0xe0)', 'TtyEraseChecked'),
                ('x = x + pos\nx = x & 4095', 'x = x + pos\nx = x & 8191',
                 'plus head next) (lit 0xfff)', 'plus head next) (lit 0x1fff)', 'TtyEraseChecked'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    source = (HERE / 'TtyWrite.form').read_text()
                    self.assertEqual(source.count(before), 1)
                    (root / 'TtyWrite.form').write_text(source.replace(before, after))
                    plan = (HERE / 'TtyWriteFlow.form').read_text()
                    if term:
                        self.assertEqual(plan.count(term), 1)
                        plan = plan.replace(term, mutation)
                    (root / 'TtyWriteFlow.form').write_text(plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module TtyWrite [0-9a-f]{64}$',
                                             b'module TtyWrite ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
