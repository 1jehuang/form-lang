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
int main(void) {
    char path[128], b[64]; struct termios t;
    int m=posix_openpt(O_RDWR|O_NOCTTY);
    CHECK(m>=0 && !grantpt(m) && !unlockpt(m) && !ptsname_r(m,path,sizeof path));
    int s=open(path,O_RDWR|O_NOCTTY);
    CHECK(s>=0 && !tcgetattr(s,&t));
    SEND(m,"ab\177c\r");
    CHECK(read(s,b,sizeof b)==3 && !memcmp(b,"ac\n",3));
    GET(m,"ab\b \bc\r\n");
    SEND(m,"\001\177z\n"); GET(s,"z\n"); GET(m,"^A\b \b\b \bz\r\n");
    SEND(m,"xy\025z\n"); GET(s,"z\n"); GET(m,"xy\b \b\b \bz\r\n");
    SEND(m,"hi\004"); CHECK(read(s,b,sizeof b)==2 && !memcmp(b,"hi",2)); GET(m,"hi");
    SEND(m,"\004"); CHECK(read(s,b,sizeof b)==0);
    SEND(s,"\nX\n"); GET(m,"\r\nX\r\n");
    puts("canonical erase kill eof onlcr");
    t.c_lflag &= ~ECHO;
    t.c_iflag |= IGNCR;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"a\rb\n"); CHECK(read(s,b,sizeof b)==3 && !memcmp(b,"ab\n",3));
    SEND(m,"discard\003ok\n"); CHECK(read(s,b,sizeof b)==3 && !memcmp(b,"ok\n",3));
    t.c_lflag |= NOFLSH;
    CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"keep\003ok\n"); CHECK(read(s,b,sizeof b)==7 && !memcmp(b,"keepok\n",7));
    // Overflow a single unfinished line. The delimiter still needs its own slot.
    char full[4100]; memset(full,'x',sizeof full); full[4099]='\n';
    CHECK(write(m,full,sizeof full)==sizeof full);
    CHECK(receive(s,full,4095)); GET(s,"\n");
    puts("igncr isig flush");
    cfmakeraw(&t); CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"\000\003\004\177\r\n"); GET(s,"\000\003\004\177\r\n");
    SEND(s,"\n\000\r"); GET(m,"\n\000\r");
    t.c_iflag=INLCR; CHECK(!tcsetattr(s,TCSANOW,&t));
    SEND(m,"A\nB"); GET(s,"A\rB");
    t.c_iflag=0; CHECK(!tcsetattr(s,TCSANOW,&t));
    for(int j=0;j<75;j++) {
        for(int i=0;i<64;i++) b[i]=(char)(j+i);
        CHECK(write(m,b,64)==64 && receive(s,b,64));
        CHECK(write(s,b,64)==64 && receive(m,b,64));
    }
    close(s); close(m);
    CHECK(!openpty(&m,&s,NULL,NULL,NULL));
    SEND(m,"ok\n"); GET(s,"ok\n"); GET(m,"ok\r\n");
    puts("raw binary inlcr wrap openpty");
    return 0;
}
'''


class TtyWrite(unittest.TestCase):
    def native(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'ttywrite'
        subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([binary], cwd=tmp.name, timeout=10)
        self.assertEqual(native, b'canonical erase kill eof onlcr\nigncr isig flush\n'
                                 b'raw binary inlcr wrap openpty\n')
        return binary, native

    def test_native(self):
        self.native()

    def test_guest(self):
        binary, native = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttywrite', binary, '--', '/ttywrite'],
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
                ('userOk buf n 0', 'userOk buf 0 0', None, None, 'ArchFlow_ptyWrite'),
                ('store8 p mark 8192', 'store8 p mark 4096', None, None, 'ArchFlow_ptyAppend'),
                ('size > p', 'size < p', 'lt p size', 'lt size p', 'TtyReservationChecked'),
                ('used >= 4096', 'used >= 4097', 'lt used (lit 0x1000)',
                 'lt used (lit 0x1001)', 'TtyPublicationChecked'),
                ('canon == 0 goto publish', 'canon == 2 goto publish',
                 'eq canon (lit 0x0) (gopublish', 'eq canon (lit 0x2) (gopublish',
                 'TtyPublicationChecked'),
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
