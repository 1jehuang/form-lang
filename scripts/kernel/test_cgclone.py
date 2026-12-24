"""clone3 direct cgroup placement. Use --native, --kvm or --tcg."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_apiprobe import BANNER, ENV, KERNEL, archive, run

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/sched.h>
#include <sys/syscall.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/utsname.h>
#include <sys/wait.h>
#include <unistd.h>

#define ROOT "/sys/fs/cgroup"
#define SAMPLE ROOT "/sample"
#define SERVICE SAMPLE "/service"
#define P "/cgroup.procs"
#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); exit(1); } } while (0)

static char *snapshot(const char *path) {
    static char buf[512];
    int fd = open(path, O_RDONLY);
    CHECK(fd >= 0);
    size_t n = 0;
    for (;;) {
        CHECK(n < sizeof(buf));
        ssize_t r = read(fd, buf+n, sizeof(buf)-n);
        CHECK(r >= 0);
        if (!r) break;
        n += r;
    }
    CHECK(!memchr(buf, 0, n) && close(fd) == 0);
    buf[n] = 0;
    return buf;
}

#define HOME "0::/sample\n"
#define TARGET "0::/sample/service\n"
#define SELF "/proc/self/cgroup"

static void move(const char *file) {
    int fd = open(file, O_WRONLY);
    CHECK(fd >= 0 && write(fd, "0", 1) == 1 && !close(fd));
}

static int rejected(long result, int error, int expected, int stale) {
    return result == -1 && (error == expected || (stale && error == ENODEV));
}

static void attempt(int fd, size_t size, int expected, int stale) {
    struct clone_args args = {.flags = CLONE_INTO_CGROUP, .exit_signal = SIGCHLD,
                              .cgroup = (unsigned)fd};
    long pid = syscall(SYS_clone3, &args, size);
    if (!pid) {
        CHECK(!expected && !strcmp(snapshot(SELF), TARGET));
        CHECK(!strcmp(snapshot("/proc/1/cgroup"), HOME));
        move(ROOT P);
        CHECK(!strcmp(snapshot(SELF), "0::/\n"));
        _exit(0);
    }
    int status;
    if (expected) {
        CHECK(rejected(pid, errno, expected, stale));
    } else {
        CHECK(pid > 1 && waitpid(pid, &status, 0) == pid && status == 0);
    }
    CHECK(waitpid(-1, &status, WNOHANG) == -1 && errno == ECHILD);
    CHECK(!strcmp(snapshot(SELF), HOME));
    CHECK(!*snapshot(SERVICE P) && !*snapshot(ROOT P));
    CHECK(!strcmp(snapshot(SAMPLE P), "1\n"));
}

static void guest(void) {
    struct utsname u;
    struct statfs fs;
    struct statx x;
    CHECK(!uname(&u) && !strcmp(u.release, "6.1.0-form") && !strcmp(u.version, "Form Kernel"));
    CHECK(getpid() == 1 && geteuid() == 0);
    CHECK(!statfs(ROOT, &fs) && fs.f_type == 0x63677270);
    CHECK(!statx(AT_FDCWD, ROOT, 0, STATX_MNT_ID_UNIQUE, &x));
    CHECK((x.stx_mask & STATX_MNT_ID_UNIQUE) && x.stx_mnt_id == 0x80000007ULL);
    CHECK(!strcmp(snapshot(SELF), "0::/\n"));
    CHECK(!mkdir(SAMPLE, 0755) && !mkdir(SERVICE, 0755));
    move(SAMPLE P);
    CHECK(!strcmp(snapshot(SELF), HOME));
    int stale = open(SERVICE, O_PATH | O_DIRECTORY);
    CHECK(stale >= 0 && !rmdir(SERVICE) && !mkdir(SERVICE, 0755));
    int dir = open(SERVICE, O_RDONLY | O_DIRECTORY);
    int path = open(SERVICE, O_PATH | O_DIRECTORY);
    int control = open(SERVICE P, O_RDONLY);
    CHECK(dir >= 0 && path >= 0 && control >= 0);
    attempt(-1, CLONE_ARGS_SIZE_VER2, EBADF, 0);
    attempt(stale, CLONE_ARGS_SIZE_VER2, EBADF, 1);
    attempt(control, CLONE_ARGS_SIZE_VER2, EBADF, 0);
    attempt(dir, CLONE_ARGS_SIZE_VER1, EINVAL, 0);
    attempt(dir, CLONE_ARGS_SIZE_VER2, 0, 0);
    attempt(path, CLONE_ARGS_SIZE_VER2, 0, 0);
    CHECK(!close(control) && !close(path) && !close(dir) && !close(stale));
    move(ROOT P);
    CHECK(!strcmp(snapshot(SELF), "0::/\n"));
    CHECK(!rmdir(SERVICE) && !rmdir(SAMPLE));
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    if (!strcmp(argv[1], "root")) guest();
    else {
        CHECK(!strcmp(argv[1], "native"));
        CHECK(!strcmp(snapshot("placement"), TARGET));
        CHECK(rejected(-1, ENODEV, EBADF, 1) && rejected(-1, EBADF, EBADF, 1));
        CHECK(!rejected(-1, ENODEV, EBADF, 0) && !rejected(-1, EBADF, EINVAL, 0));
        CHECK(!rejected(-1, ENOSYS, EBADF, 1) && !rejected(2, EBADF, EBADF, 1));
    }
    puts("cgclone:ok");
    return 37;
}
'''


class CgClone(unittest.TestCase):
    backend = None

    def test_membership(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            (root / 'proc').mkdir(parents=True)
            subprocess.run(['cc', '-static', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', root / 'init'],
                           input=PROBE.encode(), env=dict(ENV, TMPDIR=str(base)),
                           cwd=base, timeout=20, check=True)
            native = [root / 'init', 'native']
            placement = base / 'placement'
            placement.write_bytes(b'0::/sample/service\n')
            self.assertEqual(run(native, base, 10), (37, b'cgclone:ok\n', b''))
            for bad in (b'0::/sample\n', b'0::/\n', b'', b'0::/sample/service',
                        b'0::/sample/service\n\0', b'0::/sample/service\nextra'):
                placement.write_bytes(bad)
                code, out, err = run(native, base, 10)
                self.assertEqual((code, err), (1, b''), bad)
                self.assertTrue(out.startswith(b'failed line '), out)
            if self.backend == '--native':
                return
            image = base / 'boot.cpio'
            archive(root, image)
            for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
                with self.subTest(backend=backend):
                    args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs', image,
                            '--root', '--', '/init', 'root']
                    self.assertEqual(run(args, base, 600),
                                     (37, BANNER + b'cgclone:ok\n\nForm Kernel: exit 0x25 \n', b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--native', '--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    CgClone.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
