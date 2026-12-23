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
    int fd = inotify_init1(IN_NONBLOCK);
    REQUIRE(fd >= 0 && mkdir("box", 0700) == 0);
    REQUIRE(inotify_add_watch(fd, "box", IN_ONLYDIR | IN_CREATE | IN_DELETE) == 1);
    REQUIRE(mkdir("box/sub", 0700) == 0);
    REQUIRE(mkdir("box/sub", 0700) == -1 && errno == EEXIST);
    int f = open("box/sub/hidden", O_CREAT | O_RDWR, 0600);
    REQUIRE(f >= 0 && close(f) == 0);
    REQUIRE(rmdir("box/sub") == -1 && errno == ENOTEMPTY);
    REQUIRE(unlink("box/sub/hidden") == 0 && rmdir("box/sub") == 0);
    REQUIRE(unlink("box/missing") == -1 && errno == ENOENT);
    REQUIRE(!drain(fd));
    f = open("box/a", O_CREAT | O_RDWR, 0600);
    REQUIRE(f >= 0 && close(f) == 0);
    f = open("box/b", O_CREAT | O_RDWR, 0600);
    REQUIRE(f >= 0 && close(f) == 0);
    REQUIRE(!drain(fd));
    // Replacement does not generate IN_DELETE on the parent.
    REQUIRE(rename("box/a", "box/b") == 0);
    char buf[512];
    REQUIRE(read(fd, buf, sizeof buf) == -1 && errno == EAGAIN);
    REQUIRE(unlink("box/b") == 0 && !drain(fd));
    return close(fd);
}
'''


class WatchNames(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name)

    def oracle(self):
        exe = self.cwd / 'watchnames'
        subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', exe],
                       input=PROBE.encode(), check=True, timeout=30)
        native = subprocess.check_output([exe], cwd=self.cwd, timeout=30)
        self.assertEqual(native, b'1 40000100 16 sub\n1 40000200 16 sub\n'
                                 b'1 100 16 a\n1 100 16 b\n1 200 16 b\n')
        return exe, native

    def test_linux_abi(self):
        exe, native = self.oracle()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                guest = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                        '--elf', '/watchnames', exe, '--', '/watchnames'],
                                       cwd=self.cwd, stdin=subprocess.DEVNULL,
                                       capture_output=True, timeout=45)
                self.assertEqual((guest.returncode, guest.stdout),
                                 (0, b'Form Kernel: x86_64\n' + native +
                                  b'\nForm Kernel: exit 0x0 \n'), guest.stderr)

    def test_repinned(self):
        for name in ('Architecture', 'Names', 'BindingLaw', 'NamesFlow', 'DeviceNodesLaw', 'NamespaceBoundary', 'Logic',
                     'SocketMoveLaw', 'NamespaceFlow', 'NamePages', 'ResolveFlow', 'DirHandlesLaw', 'Words', 'Frame'):
            shutil.copyfile(HERE / (name + '.form'), self.cwd / (name + '.form'))
        profile = self.cwd / 'Architecture.form'
        pinned = profile.read_bytes()
        source = self.cwd / 'Names.form'
        plan = self.cwd / 'NamesFlow.form'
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
            ('ArchFlow_fsCreate', 'watchEvent v 256', 'watchEvent v 257', '', ''),
            ('ArchFlow_fsMeta_resolve', 'watchEvent v 512', 'watchEvent v 513', '', ''),
            ('CreationNoticeChecked', 'watchEvent v 256', 'watchEvent v 257',
             'event node (lit 0x100)', 'event node (lit 0x101)'),
            ('CreationNoticeChecked', 'if v == 0 goto bad\ncall watchEvent',
             'if v != 0 goto bad\ncall watchEvent',
             'eq node z (ret z) (event node (lit 0x100) (fun (ignored : V) => ret node))',
             'eq node z (event node (lit 0x100) (fun (ignored : V) => ret node)) (ret z)'),
            ('DetachNoticeChecked', 'call watchEvent v 512\nstore64 v 0',
             'store64 v 0\ncall watchEvent v 512',
             'event node (lit 0x200) (fun (ignored : V) => store node z z (ret z))',
             'store node z z (event node (lit 0x200) (fun (ignored : V) => ret z))'),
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
                updated, count = re.subn(rb'(?m)^module Names [0-9a-f]{64}$',
                                         b'module Names ' + digest[1], pinned)
                self.assertEqual(count, 1)
                profile.write_bytes(updated)
                rejected = check()
                self.assertEqual(rejected.returncode, 1, rejected.stderr)
                self.assertEqual(rejected.stderr,
                                 f'declaration {declaration} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
