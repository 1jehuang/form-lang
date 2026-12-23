"""Linux x86-64 termios2 regression and repinned proof controls."""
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
#include <pty.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <termios.h>
#include <unistd.h>

#define CHECK(c) do { if (!(c)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)

/* Wait for native asynchronous flip-buffer delivery before comparing. */
static int queued(int fd, int want) {
    struct { int n; unsigned canary; } out = {-1, 0x12345678};
    for (int i = 0; i < 1000; ++i) {
        if (ioctl(fd, FIONREAD, &out) || out.canary != 0x12345678) return 0;
        if (out.n == want) return 1;
        usleep(1000);
    }
    return 0;
}

int main(int argc, char **argv) {
    int m, s;
    CHECK(openpty(&m, &s, NULL, NULL, NULL) == 0);
    enum { SET2 = 0x402c542b, WAIT2, FLUSH2 };
    const unsigned long GET2 = 0x802c542aUL;
    struct image { unsigned flags[4]; unsigned char controls[20]; unsigned in, out; };
    _Static_assert(sizeof(struct image)==44, "x86-64 termios2");
    struct { unsigned before; struct image t; unsigned after; } packet;
    memset(&packet, 0xcd, sizeof packet);
    struct image *p = &packet.t;
    CHECK(!ioctl(m, GET2, p));
    CHECK(packet.before==0xcdcdcdcd && packet.after==0xcdcdcdcd);
    unsigned char shortbuf[37] = {[36]=77};
    CHECK(!ioctl(s, TCGETS, shortbuf) && shortbuf[36]==77 && !memcmp(shortbuf,p,36));
    CHECK(p->flags[2]==191 && p->in==38400 && p->out==38400);
    struct image base = *p;
    struct winsize w = {24,80,123,456}, got;
    CHECK(!ioctl(m,TIOCSWINSZ,&w));
    p->flags[2] |= 0xf0000;
    p->in=7; p->out=8;
    CHECK(!ioctl(s,SET2,p));
    CHECK(!ioctl(m,GET2,p) && p->flags[2]==0xf00bf && p->in==38400 && p->out==38400);
    CHECK(!ioctl(s,TCGETS,shortbuf) && !memcmp(shortbuf,p,36) && shortbuf[36]==77);
    CHECK(!ioctl(m,WAIT2,&base));
    struct termios t;
    CHECK(!tcgetattr(s,&t));
    t.c_lflag &= ~(ECHO|ICANON);
    t.c_iflag &= ~(IXON|ICRNL);
    t.c_cc[VMIN]=1; t.c_cc[VTIME]=0;
    CHECK(!tcsetattr(s,TCSADRAIN,&t));
    CHECK(!ioctl(m,GET2,p) && p->flags[3]==t.c_lflag && p->flags[0]==t.c_iflag);
    cfmakeraw(&t);
    CHECK(!tcsetattr(m,TCSANOW,&t) && !ioctl(s,GET2,p));
    CHECK(p->in==38400 && p->out==38400 && p->flags[3]==t.c_lflag);
    CHECK(write(m,"hi",2)==2 && queued(s,2));
    unsigned long commands[]={GET2,SET2,WAIT2,FLUSH2};
    for(int i=0;i<4;i++) CHECK(ioctl(s,commands[i],(void *)1)==-1 && errno==EFAULT);
    if(argc>1) {
        struct image unsupported=*p;
        unsupported.flags[2]=0x10b0; /* BOTHER */
        CHECK(ioctl(s,FLUSH2,&unsupported)==-1 && errno==EOPNOTSUPP);
        unsupported.flags[2]=0xe00bf;
        CHECK(ioctl(s,FLUSH2,&unsupported)==-1 && errno==EOPNOTSUPP);
        CHECK(!ioctl(s,GET2,&unsupported) && !memcmp(&unsupported,p,44));
    }
    CHECK(!ioctl(m,WAIT2,p) && queued(s,2));
    CHECK(!ioctl(s,FLUSH2,&base) && queued(s,0));
    CHECK(!ioctl(s,GET2,p) && !memcmp(p,&base,44));
    CHECK(packet.before==0xcdcdcdcd && packet.after==0xcdcdcdcd);
    CHECK(!ioctl(s,TIOCGWINSZ,&got) && !memcmp(&w,&got,8));
    close(s);
    close(m);
    puts("extended tty ok");
    return 0;
}
'''


class ExtendedTTY(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def native(self):
        exe = self.root / 'extendedtty'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', exe, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([exe], cwd=self.root, capture_output=True, timeout=15)
        self.assertEqual((native.returncode, native.stdout), (0, b'extended tty ok\n'), native.stderr)
        return exe, native.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, expected = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/extendedtty', exe, '--', '/extendedtty', 'profile'],
                                        cwd=self.root, stdin=subprocess.DEVNULL,
                                        capture_output=True, timeout=45)
                self.assertEqual((result.returncode, result.stdout),
                                 (0, b'Form Kernel: x86_64\n' + expected +
                                  b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'TtySettings', 'TtySettingsFlow', 'TtySettingsLaw', 'Words'):
            shutil.copyfile(HERE / (name + '.form'), self.root / (name + '.form'))
        profile = self.root / 'Architecture.form'
        pinned = profile.read_bytes()
        frame = self.root / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', 'TtySettings.form', frame],
                                  cwd=self.root, capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        for before, after, plan_before, plan_after, declaration in (
            ('userOk arg 44 1', 'userOk arg 43 1', 'extended := checked (lit 0x2c)',
             'extended := checked (lit 0x2b)', 'TtyAccessChecked'),
            ('userOk arg 44 0', 'userOk arg 36 0', 'valid arg (lit 0x2c) z',
             'valid arg (lit 0x24) z', 'TtyPublishChecked'),
            ('store32 arg 38400 40', 'store32 arg 38400 41', 'write32 arg (lit 0x28)',
             'write32 arg (lit 0x29)', 'TtyAccessChecked'),
            ('0xf00bf','0xe00bf','0xf00bf','0xe00bf','TtyPublishChecked'),
            ('0x402c542d goto discard','0x402c542c goto discard',None,None,'ArchFlow_ptySet'),
        ):
            with self.subTest(mutation=after):
                profile.write_bytes(pinned)
                source = (HERE / 'TtySettings.form').read_text()
                self.assertEqual(source.count(before), 1)
                (self.root / 'TtySettings.form').write_text(source.replace(before, after))
                plan = (HERE / 'TtySettingsFlow.form').read_text()
                if plan_before:
                    self.assertEqual(plan.count(plan_before), 1)
                    plan = plan.replace(plan_before, plan_after)
                (self.root / 'TtySettingsFlow.form').write_text(plan)
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module TtySettings [0-9a-f]{64}$',
                                         b'module TtySettings ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr, f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
