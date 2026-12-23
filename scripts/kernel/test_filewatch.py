"""Native inotify ABI oracle and repinned proof regressions."""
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
#include <sys/inotify.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

#define REQUIRE(x) do { if (!(x)) return __LINE__; } while (0)
static int drain(int fd) {
    _Alignas(struct inotify_event) char buf[1024];
    struct pollfd p = {fd, POLLIN, 0};
    REQUIRE(poll(&p, 1, 0) == 1 && p.revents == POLLIN);
    int n = read(fd, buf, sizeof buf);
    REQUIRE(n > 0);
    for (int i = 0; i < n;) {
        struct inotify_event *e = (void *)(buf+i);
        REQUIRE(n-i >= sizeof *e && e->len <= n-i-sizeof *e && !e->cookie);
        printf("%d %x %u %.*s\n", e->wd, e->mask, e->len, (int)e->len, e->name);
        i += sizeof *e + e->len;
    }
    REQUIRE(!poll(&p, 1, 0));
    REQUIRE(read(fd, buf, sizeof buf) == -1 && errno == EAGAIN);
    return 0;
}
int main(void) {
    int first = syscall(SYS_inotify_init);
    REQUIRE(first >= 0 && close(first) == 0);
    REQUIRE(inotify_init1(1) == -1 && errno == EINVAL);
    int fd = inotify_init1(IN_NONBLOCK | IN_CLOEXEC);
    REQUIRE(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC);
    REQUIRE(mkdir("watchbox", 0700) == 0);
    int dir = inotify_add_watch(fd, "watchbox", IN_ONLYDIR | IN_CREATE | IN_DELETE | IN_MODIFY);
    REQUIRE(dir == 1);
    const char *path = "watchbox/item";
    int f = open(path, O_CREAT | O_EXCL | O_RDWR, 0600);
    REQUIRE(f >= 0);
    int file = inotify_add_watch(fd, path, IN_MODIFY);
    REQUIRE(file == 2);
    REQUIRE(inotify_add_watch(fd, path, IN_MODIFY | IN_MASK_ADD) == file);
    REQUIRE(inotify_add_watch(fd, path, IN_MODIFY | IN_MASK_CREATE) == -1 && errno == EEXIST);
    char buf[16];
    REQUIRE(read(fd, buf, sizeof buf) == -1 && errno == EINVAL);
    REQUIRE(write(f, "a", 1) == 1);
    int alias = dup(fd);
    REQUIRE(alias >= 0 && close(fd) == 0);
    REQUIRE(!drain(alias));
    REQUIRE(inotify_rm_watch(alias, dir) == 0);
    REQUIRE(inotify_rm_watch(alias, dir) == -1 && errno == EINVAL);
    REQUIRE(write(f, "b", 1) == 1 && write(f, "c", 1) == 1);
    REQUIRE(inotify_rm_watch(alias, file) == 0);
    REQUIRE(!drain(alias));
    REQUIRE(inotify_add_watch(alias, path, IN_ONESHOT | IN_MODIFY) == 3);
    REQUIRE(write(f, "d", 1) == 1 && write(f, "e", 1) == 1);
    REQUIRE(!drain(alias));
    REQUIRE(close(f) == 0);
    REQUIRE(inotify_add_watch(alias, "watchbox", IN_DELETE) == 4);
    REQUIRE(unlink(path) == 0 && !drain(alias));
    REQUIRE(close(alias) == 0);
    return 0;
}
'''


class FileWatch(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def oracle(self):
        exe = self.cwd / 'filewatch'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', exe],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([exe], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'1 100 16 item\n1 2 16 item\n2 2 0 \n1 8000 0 \n'
                                 b'2 2 0 \n2 8000 0 \n3 2 0 \n3 8000 0 \n4 200 16 item\n')
        return exe, native

    def test_linux_abi(self):
        exe, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                guest = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                        '--elf', '/filewatch', exe, '--', '/filewatch'],
                                       cwd=self.cwd, stdin=subprocess.DEVNULL,
                                       capture_output=True, timeout=45)
                self.assertEqual((guest.returncode, guest.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), guest.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Notify', 'NotifyFlow', 'NotifyLaw', 'Words', 'Frame'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        source = self.cwd / 'Notify.form'
        plan = self.cwd / 'NotifyFlow.form'
        code, flow = source.read_text(), plan.read_text()
        frame = self.cwd / 'frame'

        def check():
            return subprocess.run([FORM, '--proof-frame', source.name, frame], cwd=self.cwd,
                                  capture_output=True, timeout=30)

        valid = check()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        good = frame.read_bytes()
        self.assertTrue(good)
        cases = (
            ('ArchFlow_watchSlot', 'index = index & 7', 'index = index & 15', '', ''),
            ('NotifyOwner', 'rc != 14 goto invalid', 'rc != 13 goto invalid',
             'eq rc7 (lit 0xe)', 'eq rc7 (lit 0xd)'),
            ('ArchFlow_watchIO_scan', 'size > count', 'size < count', '', ''),
            ('NotifyAdmission', 'n >= 8 goto done', 'n >= 9 goto done',
             'lt n0 (lit 0x8)', 'lt n0 (lit 0x9)'),
            ('NotifyReserve', 'n < 7 goto append', 'n < 8 goto append',
             'lt n (lit 0x7)', 'lt n (lit 0x8)'),
            ('NotifyPublication', 'n = n + 1', 'n = n + 2',
             'plus n (lit 0x1)', 'plus n (lit 0x2)'),
            ('NotifyReadable', 'userOk buf size 1', 'userOk buf size 0',
             'userOk buf size (lit 0x1)', 'userOk buf size (lit 0x0)'),
            ('NotifyReadable', 'size > 272', 'size > 273',
             'lt (lit 0x110) size', 'lt (lit 0x111) size'),
        )
        for declaration, old, new, before, after in cases:
            with self.subTest(mutation=new):
                profile.write_bytes(pinned)
                self.assertEqual(code.count(old), 1)
                source.write_text(code.replace(old, new))
                if before:
                    self.assertEqual(flow.count(before), 1)
                plan.write_text(flow.replace(before, after))
                stale = check()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module Notify [0-9a-f]{64}$',
                                         b'module Notify ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
