"""Run python3 scripts/kernel/test_ownerabi.py --kvm (or --tcg)."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, LOADER, archive, copy_public, public_source

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <sys/syscall.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/auxv.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

static int status(const char *line, unsigned id) {
    unsigned a, b, c, d;
    return sscanf(line, "%u%u%u%u", &a, &b, &c, &d) == 4 &&
           a == id && b == id && c == id && d == id;
}

int main(int argc, char **argv) {
    if (argc == 2) {
        execl("/init", "init", argv[1], "exec", (char *)0);
        return 90;
    }
    CHECK(argc == 3);
    unsigned id = !strcmp(argv[1], "0") ? 0 : 1000;
    CHECK(getuid() == id && geteuid() == id && getgid() == id && getegid() == id);
    uid_t u = -1, e = -1, s = -1;
    gid_t g = -1, h = -1, t = -1;
    CHECK(!getresuid(&u, &e, &s) && u == id && e == id && s == id);
    CHECK(!getresgid(&g, &h, &t) && g == id && h == id && t == id);
    const unsigned keys[] = {AT_UID, AT_EUID, AT_GID, AT_EGID};
    for (int i = 0; i < 4; ++i) {
        errno = 0;
        CHECK(getauxval(keys[i]) == id && !errno);
    }
    int fd = open("/tmp/owned", O_CREAT|O_EXCL|O_WRONLY, 0600);
    CHECK(fd >= 0 && !close(fd));
    struct stat st;
    struct statx sx;
    memset(&st, -1, sizeof st);
    memset(&sx, -1, sizeof sx);
    CHECK(!stat("/tmp/owned", &st) && S_ISREG(st.st_mode));
    CHECK(st.st_uid == id && st.st_gid == id);
    CHECK(!syscall(SYS_statx, AT_FDCWD, "/tmp/owned", 0, STATX_BASIC_STATS, &sx));
    CHECK((sx.stx_mask & (STATX_UID|STATX_GID)) == (STATX_UID|STATX_GID));
    CHECK(S_ISREG(sx.stx_mode) && sx.stx_uid == id && sx.stx_gid == id);
    FILE *f = fopen("/proc/self/status", "r");
    CHECK(f);
    char line[512];
    int users = 0, groups = 0;
    while (fgets(line, sizeof line, f)) {
        if (!strncmp(line, "Uid:", 4)) { CHECK(status(line+4, id)); users++; }
        if (!strncmp(line, "Gid:", 4)) { CHECK(status(line+4, id)); groups++; }
    }
    CHECK(!ferror(f) && !fclose(f) && users == 1 && groups == 1);
    int pair[2];
    struct ucred peer = {-1, -1, -1};
    socklen_t len = sizeof peer;
    CHECK(!socketpair(AF_UNIX, SOCK_STREAM, 0, pair));
    CHECK(!getsockopt(pair[0], SOL_SOCKET, SO_PEERCRED, &peer, &len));
    CHECK(len == sizeof peer && peer.pid == getpid() && peer.uid == id && peer.gid == id);
    sigset_t set;
    siginfo_t info;
    memset(&info, -1, sizeof info);
    sigemptyset(&set);
    sigaddset(&set, SIGUSR1);
    CHECK(!sigprocmask(SIG_BLOCK, &set, NULL) && !kill(getpid(), SIGUSR1));
    CHECK(sigtimedwait(&set, &info, &(struct timespec){0}) == SIGUSR1);
    CHECK(info.si_pid == getpid() && info.si_uid == id);
    printf("owner:%u\n", getuid());
    return 37;
}
'''


def stage(root):
    for directory in ('lib64', 'usr/lib', 'proc', 'tmp'):
        (root / directory).mkdir(parents=True)
    copy_public(Path(LOADER), root / LOADER[1:])
    copy_public(Path('/usr/lib/libc.so.6'), root / 'usr/lib/libc.so.6')
    subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', root / 'init'],
                   input=PROBE.encode(), env=dict(ENV, TMPDIR=str(root.parent)),
                   cwd=root.parent, timeout=20, check=True)


def run(args, cwd, timeout):
    result = subprocess.run(args, cwd=cwd, env=ENV, input=b'', capture_output=True, timeout=timeout)
    return result.returncode, result.stdout, result.stderr


def native(root, owner, expected):
    return run([public_source(Path('/usr/bin/bwrap')), '--unshare-all', '--unshare-user',
                '--uid', owner, '--gid', owner, '--cap-drop', 'ALL', '--die-with-parent',
                '--ro-bind', root, '/', '--proc', '/proc', '--tmpfs', '/tmp', '--chdir', '/',
                '--', '/init', expected], root.parent, 10)


class OwnerABI(unittest.TestCase):
    backend = None

    def test_owner(self):
        for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
            with self.subTest(backend=backend):
                self.check_owner(backend)

    def check_owner(self, backend):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            image = base / 'boot.cpio'
            stage(root)
            archive(root, image)
            launcher = [KERNEL, backend, '--report', '--memory', '512']
            boot = ['--initramfs', image]
            for bad in (['--root'], [*boot, '--root', '--root']):
                self.assertEqual(run([*launcher, *bad, '--', '/init', '0'], base, 10),
                                 (1, b'', b'form-kernel: invalid arguments or bindings (see --help)\n'))
            for owner, options in [('1000', []), ('0', ['--root'])]:
                with self.subTest(owner=owner):
                    ref = native(root, owner, owner)
                    self.assertEqual(ref, (37, f'owner:{owner}\n'.encode(), b''))
                    args = [*launcher, *boot, *options, '--', '/init', owner]
                    self.assertEqual(run(args, base, 600),
                                     (37, BANNER + ref[1] + b'\nForm Kernel: exit 0x25 \n', b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    OwnerABI.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
