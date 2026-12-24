"""Unix98 Linux PTY settings regression and repinned proof controls."""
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
    unsigned char initial[36] = {
        0,5,0,0, 5,0,0,0, 191,0,0,0, 59,138,0,0,
        0,3,28,127,21,4,0,1, 0,17,19,26,0,18,15,23,22,0,0,0
    };
    unsigned char buf[37];
    memset(buf, 0xcc, sizeof buf);
    CHECK(ioctl(m, TCGETS, buf) == 0 && buf[36] == 0xcc && !memcmp(buf, initial, 36));
    struct termios t;
    CHECK(tcgetattr(s, &t) == 0);
    CHECK((t.c_lflag & (ICANON|ECHO|ISIG)) == (ICANON|ECHO|ISIG));
    CHECK(t.c_cc[VERASE] == 127 && t.c_cc[VEOF] == 4);
    cfmakeraw(&t);
    t.c_cc[VERASE] = 8;
    CHECK(tcsetattr(s, TCSANOW, &t) == 0);
    /* glibc tcgetattr may synthesize CIBAUD when it is implicit. */
    t.c_cflag &= ~CIBAUD;
    CHECK(ioctl(m, TCGETS, buf) == 0 && !memcmp(buf, &t, 36));
    t.c_cflag |= 0xf0000;
    CHECK(ioctl(s, TCSETS, &t) == 0);
    CHECK(ioctl(s, TCGETS, buf) == 0 && !memcmp(buf, &t, 36));
    t.c_cflag &= ~CIBAUD;
    CHECK(tcsetattr(m, TCSADRAIN, &t) == 0);
    struct winsize w = {31, 91, 800, 500}, r;
    CHECK(ioctl(m, TIOCSWINSZ, &w) == 0);
    CHECK(ioctl(s, TIOCGWINSZ, &r) == 0 && !memcmp(&r, &w, 8));
    w.ws_row = 44;
    CHECK(ioctl(s, TIOCSWINSZ, &w) == 0);
    CHECK(ioctl(m, TIOCGWINSZ, &r) == 0 && !memcmp(&r, &w, 8));
    unsigned long req[] = {TCGETS,TCSETS,TCSETSW,TCSETSF,TIOCGWINSZ,TIOCSWINSZ,FIONREAD};
    for (int i = 0; i < 7; ++i) {
        errno = 0;
        CHECK(ioctl(i & 1 ? m : s, req[i], (void *)1) == -1 && errno == EFAULT);
    }
    CHECK(ioctl(s, TCFLSH, 3) == -1 && errno == EINVAL);
    CHECK(ioctl(m, TCFLSH, 0x100000000UL) == -1 && errno == EINVAL);
    CHECK(ioctl(s, TCGETS, buf) == 0 && !memcmp(buf, &t, 36));
    CHECK(ioctl(m, TIOCGWINSZ, &r) == 0 && !memcmp(&r, &w, 8));
    CHECK(write(m, "abc", 3) == 3 && queued(s, 3));
    CHECK(write(s, "xy", 2) == 2 && queued(m, 2));
    CHECK(tcflush(s, TCOFLUSH) == 0 && queued(m, 2));
    CHECK(tcflush(m, TCIOFLUSH) == 0 && queued(m, 0) && queued(s, 3));
    CHECK(tcflush(s, TCIFLUSH) == 0 && queued(s, 0));
    CHECK(write(m, "x", 1) == 1 && queued(s, 1));
    if (argc > 1) {
        /* Explicit profile refusals are intentionally not Linux behavior. */
        t.c_cc[VTIME] = 1;
        CHECK(ioctl(s, TCSETSF, &t) == -1 && errno == EOPNOTSUPP);
        t.c_cc[VTIME] = 0;
        t.c_cc[VMIN] = 2;
        CHECK(ioctl(m, TCSETS, &t) == -1 && errno == EOPNOTSUPP);
        t.c_cc[VMIN] = 1;
        CHECK(queued(s, 1) && ioctl(s, TCGETS, buf) == 0 && !memcmp(buf, &t, 36));
    }
    CHECK(ioctl(m, TCSETSF, initial) == 0 && queued(s, 0));
    CHECK(write(m, "ab\004", 3) == 3 && queued(s, 2));
    CHECK(tcsetattr(s, TCSANOW, &t) == 0 && queued(s, 3));
    CHECK(read(s, buf, 3) == 3 && !memcmp(buf, "ab\0", 3));
    CHECK(write(m, "xyz", 3) == 3 && queued(s, 3));
    CHECK(ioctl(s, TCSETS, initial) == 0 && queued(s, 3));
    CHECK(read(s, buf, 3) == 3 && !memcmp(buf, "xyz", 3));
    CHECK(ioctl(s, TCGETS, buf) == 0 && !memcmp(buf, initial, 36));
    close(s);
    close(m);
    /* x86-64 termios2, agetty raw edit and both close orders. */
    struct settings2 {
        unsigned input, output, control, local;
        unsigned char line, cc[19];
        unsigned ispeed, ospeed;
    } raw = {0, 5, 0, 0, 0, {[VMIN] = 1}, 38400, 38400}, got;
    _Static_assert(sizeof raw == 44, "termios2 ABI");
    for (int first = 0; first < 2; ++first) {
        CHECK(openpty(&m, &s, NULL, NULL, NULL) == 0);
        for (unsigned mode = 0; mode < 8; ++mode) {
            /* Raw x86 termios2 uses selector 15, not libc's speed_t value. */
            const unsigned speed = 15;
            raw.control = CS8 | CREAD | speed | (mode & 1 ? HUPCL : 0)
                          | (mode & 2 ? CLOCAL : 0) | (mode & 4 ? speed << 16 : 0);
            CHECK(ioctl(s, 0x402c542bUL, &raw) == 0);
            CHECK(ioctl(m, 0x802c542aUL, &got) == 0 && !memcmp(&got, &raw, 44));
            CHECK(ioctl(s, TCGETS, buf) == 0 && !memcmp(buf, &raw, 36));
        }
        CHECK(write(m, "a", 1) == 1 && queued(s, 1));
        if (argc > 1) {
            /* Refused TCSETSF2 must not discard input or publish. */
            unsigned toggle[] = {1, 1 << 16, 0x1000, PARENB, CSTOPB, CREAD, CSIZE, CRTSCTS};
            for (unsigned i = 0; i < sizeof toggle / sizeof *toggle; ++i) {
                struct settings2 bad = raw;
                bad.control ^= toggle[i];
                CHECK(ioctl(s, 0x402c542dUL, &bad) == -1 && errno == EOPNOTSUPP);
                CHECK(ioctl(s, 0x802c542aUL, &got) == 0 && !memcmp(&got, &raw, 44));
            }
        }
        CHECK(queued(s, 1) && read(s, buf, 1) == 1 && buf[0] == 'a');
        if (first) {
            CHECK(close(m) == 0);
            CHECK(write(s, "x", 1) == -1 && errno == EIO);
            CHECK(close(s) == 0);
        } else {
            CHECK(close(s) == 0);
            CHECK(read(m, buf, 1) == -1 && errno == EIO);
            CHECK(close(m) == 0);
        }
    }
    puts("tty settings ok");
    return 0;
}
'''


class TtySettings(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def native(self):
        exe = self.root / 'ttysettings'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', exe, '-lutil'],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.run([exe], cwd=self.root, capture_output=True, timeout=15)
        self.assertEqual((native.returncode, native.stdout), (0, b'tty settings ok\n'), native.stderr)
        return exe, native.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, expected = self.native()
        for backend in ('--tcg', '--kvm'):
            with self.subTest(backend=backend):
                result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                         '--elf', '/ttysettings', exe, '--', '/ttysettings', 'profile'],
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
            ('userOk arg 36 1', 'userOk arg 35 1', 'get := checked (lit 0x24)',
             'get := checked (lit 0x23)', 'TtyAccessChecked'),
            ('userOk arg 8 0', 'userOk arg 8 1', 'resize := checked (lit 0x8) z',
             'resize := checked (lit 0x8) one', 'TtyAccessChecked'),
            ('store32 arg v', 'store64 arg v', 'write32 arg z v',
             'write64 arg z v', 'TtyAccessChecked'),
            ('userOk arg 36 0', 'userOk arg 35 0', 'valid arg (lit 0x24) z',
             'valid arg (lit 0x23) z', 'TtyPublishChecked'),
            ('0xfffff3ff', '0xfffff7ff', '0xfffff3ff', '0xfffff7ff', 'TtyPublishChecked'),
            ('0xfffff3ff', '0xfffffbff', '0xfffff3ff', '0xfffffbff', 'TtyPublishChecked'),
            ('0xfffff3ff', '0xfffff2ff', '0xfffff3ff', '0xfffff2ff', 'TtyPublishChecked'),
            ('if v == 191', 'if v == 190', 'eq fixed (lit 0xbf)',
             'eq fixed (lit 0xbe)', 'TtyPublishChecked'),
            ('0xf00bf', '0xe00bf', '0xf00bf', '0xe00bf', 'TtyPublishChecked'),
            ('load8 arg 22', 'load8 arg 21', 'read8 arg (lit 0x16)',
             'read8 arg (lit 0x15)', 'TtyPublishChecked'),
            ('kCopy v arg 36', 'kCopy v arg 37', 'arg (lit 0x24) (fun (r : V) => ret z)',
             'arg (lit 0x25) (fun (r : V) => ret z)', 'TtyPublishChecked'),
            ('call ptyRaise h 28', 'call ptyRaise h 29', None, None, 'ArchFlow_ptySettings'),
            ('store8 p 1 8192', 'store8 p 1 8193', None, None, 'ArchFlow_ptyTransition_walk'),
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
