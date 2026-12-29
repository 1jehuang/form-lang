"""Exercise supplementary groups only inside fixed-identity Form guests."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, archive

# Never execute this probe on the host, even to obtain reference results.
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <linux/capability.h>
#include <stdint.h>
#include <string.h>
#include <sys/syscall.h>
#include <sys/utsname.h>
#include <unistd.h>

static int unchanged(unsigned int owner) {
    uid_t u, e, s;
    gid_t g, h, t, marker = 12345;
    struct __user_cap_header_struct header = {_LINUX_CAPABILITY_VERSION_3, 0};
    uint32_t bits[6] = {1,1,1,1,1,1};
    if (getresuid(&u, &e, &s) || u != owner || e != owner || s != owner ||
        getresgid(&g, &h, &t) || g != owner || h != owner || t != owner ||
        getgroups(0, NULL) || getgroups(1, &marker) || marker != 12345 ||
        syscall(SYS_capget, &header, bits)) return 0;
    for (int i = 0; i < 6; ++i) if (bits[i]) return 0;
    return 1;
}

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)
#define REQUEST(count, ptr, expected) do { \
    errno = 0; \
    long rc = syscall(SYS_setgroups, (long)(count), (ptr)); \
    CHECK((expected) ? rc == -1 && errno == (expected) : rc == 0); \
    CHECK(unchanged(owner)); \
} while (0)

int main(int argc, char **argv) {
    struct utsname os;
    CHECK(argc == 2 && !uname(&os) && !strcmp(os.version, "Form Kernel"));
    unsigned int owner = !strcmp(argv[1], "root") ? 0 : 1000;
    gid_t groups[] = {0, 10001};
    const gid_t *bad = (const gid_t *)1;
    int empty = owner ? EPERM : 0;
    CHECK(unchanged(owner));
    REQUEST(1, groups, EPERM);
    REQUEST(2, groups, EPERM);
    REQUEST(1, bad, EPERM);
    REQUEST(-1, NULL, EPERM);
    REQUEST(0, NULL, empty);
    REQUEST(0, bad, empty);
    // Linux takes an int count: upper register bits are not part of it.
    REQUEST(0x100000000L, groups, empty);
    REQUEST(0x100000001L, groups, EPERM);
    REQUEST(0, NULL, empty);
    CHECK(groups[0] == 0 && groups[1] == 10001);
    return 0;
}
'''


class SupplementaryGroups(unittest.TestCase):
    def run_guest(self, root):
        if 0 in (os.getuid(), os.geteuid()):
            self.fail('run unprivileged')
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            image = Path(tmp).resolve() / 'groups.cpio'
            tree = image.parent / 'root'
            tree.mkdir()
            probe = tree / 'groups'
            subprocess.run(['cc', '-Wall', '-Wextra', '-Werror', '-static', '-O2', '-x', 'c', '-', '-o', probe],
                           cwd=tmp, env=dict(ENV, TMPDIR=tmp), input=PROBE.encode(),
                           check=True, timeout=30)
            archive(tree, image)
            mode = ['--root'] if root else []
            result = subprocess.run([KERNEL, '--kvm', '--cpus', '1', *mode, '--report', '--memory', '256',
                                     '--initramfs', image, '--', '/groups', 'root' if root else 'user'],
                                    cwd=tmp, env=ENV, stdin=subprocess.DEVNULL,
                                    capture_output=True, timeout=45)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (0, BANNER + b'\nForm Kernel: exit 0x0 \n', b''))

    def test_unprivileged(self):
        self.run_guest(False)

    def test_root(self):
        self.run_guest(True)


if __name__ == '__main__':
    unittest.main()
