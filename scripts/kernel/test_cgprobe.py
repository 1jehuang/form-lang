"""Direct and recursive membership snapshots. Use --native, --kvm or --tcg."""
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
#include <limits.h>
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

// Exact unordered set of at most two leaders. Zero denotes an absent slot.
static int members(const char *s, int a, int b) {
    while (*s) {
        int pid = 0;
        if (*s < '1' || *s > '9') return 0;
        while (*s >= '0' && *s <= '9') {
            int digit = *s++ - '0';
            if (pid > (INT_MAX-digit)/10) return 0;
            pid = 10*pid + digit;
        }
        if (*s++ != '\n') return 0;
        if (pid == a) a = 0;
        else if (pid == b) b = 0;
        else return 0;
    }
    return !a && !b;
}

static void group(const char *path, int a, int b, int populated) {
    char file[128];
    snprintf(file, sizeof(file), "%s" P, path);
    CHECK(members(snapshot(file), a, b));
    snprintf(file, sizeof(file), "%s/cgroup.events", path);
    CHECK(!strcmp(snapshot(file), populated ? "populated 1\nfrozen 0\n" : "populated 0\nfrozen 0\n"));
}

static void move(const char *path, const char *text, int error) {
    int fd = open(path, O_WRONLY);
    CHECK(fd >= 0);
    ssize_t n = write(fd, text, strlen(text));
    if (error) CHECK(n == -1 && errno == error);
    else CHECK(n == (ssize_t)strlen(text));
    CHECK(close(fd) == 0);
}

static void identity(const char *path) {
    CHECK(!strcmp(snapshot("/proc/self/cgroup"), path));
    CHECK(!strcmp(snapshot("/proc/1/cgroup"), path));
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
    identity("0::/\n");
    CHECK(members(snapshot(ROOT P), 1, 0));
    CHECK(!mkdir(SAMPLE, 0755) && !mkdir(SERVICE, 0755));
    CHECK(!*snapshot(SAMPLE "/cgroup.controllers"));
    CHECK(!strcmp(snapshot(SERVICE "/cgroup.type"), "domain\n"));
    group(SAMPLE, 0, 0, 0);
    group(SERVICE, 0, 0, 0);
    move(SAMPLE P, "0\n", 0);
    identity("0::/sample\n");
    CHECK(members(snapshot(ROOT P), 0, 0));
    group(SAMPLE, 1, 0, 1);
    int gate[2];
    CHECK(!pipe(gate));
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        char byte;
        close(gate[1]);
        _exit(read(gate[0], &byte, 1) == 1 && !strcmp(snapshot("/proc/self/cgroup"), "0::/sample/service\n") ? 0 : 2);
    }
    CHECK(!close(gate[0]));
    char proc[64], pid[32];
    snprintf(proc, sizeof(proc), "/proc/%d/cgroup", child);
    snprintf(pid, sizeof(pid), "%d\n", child);
    CHECK(!strcmp(snapshot(proc), "0::/sample\n"));
    group(SAMPLE, 1, child, 1);
    move(SERVICE P, pid, 0);
    CHECK(rmdir(SERVICE) == -1 && errno == EBUSY);
    move(ROOT P, "1", 0);
    for (int i=0; i<3; i++) {
        if (i == 1) move(SAMPLE P, "1x\n", EINVAL);
        if (i == 2) move(SAMPLE P, "999999", ESRCH);
        identity("0::/\n");
        CHECK(!strcmp(snapshot(proc), "0::/sample/service\n"));
        CHECK(members(snapshot(ROOT P), 1, 0));
        group(SAMPLE, 0, 0, 1);
        group(SERVICE, child, 0, 1);
    }
    CHECK(write(gate[1], "x", 1) == 1 && !close(gate[1]));
    int status;
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    group(SERVICE, 0, 0, 0);
    group(SAMPLE, 0, 0, 0);
    int stale = open(SERVICE P, O_WRONLY);
    CHECK(stale >= 0 && !rmdir(SERVICE) && !mkdir(SERVICE, 0755));
    CHECK(write(stale, "0", 1) == -1 && !close(stale));
    identity("0::/\n");
    group(SERVICE, 0, 0, 0);
    CHECK(!rmdir(SERVICE) && !rmdir(SAMPLE));
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    if (!strcmp(argv[1], "root")) guest();
    else {
        CHECK(!strcmp(argv[1], "native"));
        CHECK(members(snapshot("leaders"), 1, 12));
        CHECK(members("", 0, 0) && members("12\n", 12, 0));
    }
    puts("cgprobe:ok");
    return 37;
}
'''


class CgProbe(unittest.TestCase):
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
            leaders = base / 'leaders'
            leaders.write_bytes(b'12\n1\n')
            self.assertEqual(run(native, base, 10), (37, b'cgprobe:ok\n', b''))
            for bad in (b'12\n', b'1\n12\n1\n', b'1\n123\n', b'1\n12', b'1\n12x\n',
                        b'1\n4294967308\n', b'1\n12\n\0', b'0\n1\n12\n'):
                leaders.write_bytes(bad)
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
                                     (37, BANNER + b'cgprobe:ok\n\nForm Kernel: exit 0x25 \n', b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--native', '--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    CgProbe.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
