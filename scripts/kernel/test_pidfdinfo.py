"""Compare fdinfo file metadata and the Pid/NSpid projection, not all of procfs."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


EXPECTED = ('pidfd live=match dup=match invalid=ENOENT closed=ENOENT reused=absent\n'
            'zombie=match wait=31 reaped=-1/-1 ioctl=ESRCH wait=ECHILD\n')
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/sched.h>
#include <poll.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/ioctl.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { fprintf(stderr, "line %d errno %d: %s\n", __LINE__, errno, #x); return 1; } } while (0)
#define MISSING(dir, name) CHECK(openat(dir, name, O_RDONLY | O_CLOEXEC) == -1 && errno == ENOENT)
struct info { uint64_t mask, cgroup; uint32_t pid, tgid, ppid, ids[8], pad; };
_Static_assert(sizeof(struct info) == 64, "PIDFD_GET_INFO v0");
#define GET_INFO _IOWR(0xff, 11, struct info)

static int identified(int fd, unsigned pid) {
    struct info p = {.mask = 1};
    return ioctl(fd, GET_INFO, &p) == 0 && (p.mask & 1) &&
           p.pid == pid && p.tgid == pid && p.ppid == (unsigned)getpid();
}

/* A zero expectation means no pidfd fields, as for a Linux pipe. */
static int projection(const char *buf, size_t size, int pid) {
    char pair[64] = "";
    if (pid) snprintf(pair, sizeof pair, "Pid:\t%d\nNSpid:\t%d\n", pid, pid);
    const char *next = pair;
    size_t left = strlen(pair);
    while (size) {
        const char *nl = memchr(buf, '\n', size);
        if (!nl) return 0;
        size_t n = nl + 1 - buf;
        if ((n >= 4 && !memcmp(buf, "Pid:", 4)) || (n >= 6 && !memcmp(buf, "NSpid:", 6))) {
            if (n > left || memcmp(buf, next, n)) return 0;
            next += n;
            left -= n;
        }
        buf += n;
        size -= n;
    }
    return left == 0;
}

static int read_view(int meta, int pid) {
    CHECK(meta >= 0 && fcntl(meta, F_GETFD) == FD_CLOEXEC);
    /* read_virtual_file_fd checks the file type before it attempts a read. */
    struct stat st, at;
    struct statx x;
    CHECK(!syscall(SYS_fstat, meta, &st));
    CHECK(st.st_mode == (S_IFREG | 0444) && !st.st_rdev && !st.st_size);
    CHECK(st.st_nlink == 1 && st.st_ino);
    CHECK(!syscall(SYS_newfstatat, meta, "", &at, AT_EMPTY_PATH));
    CHECK(at.st_mode == st.st_mode && at.st_ino == st.st_ino && at.st_dev == st.st_dev);
    CHECK(at.st_nlink == 1 && !at.st_rdev && !at.st_size);
    CHECK(!syscall(SYS_statx, meta, "", AT_EMPTY_PATH, STATX_BASIC_STATS, &x));
    CHECK((x.stx_mask & STATX_BASIC_STATS) == STATX_BASIC_STATS);
    CHECK(x.stx_mode == st.st_mode && x.stx_ino == st.st_ino && x.stx_nlink == 1);
    CHECK(!x.stx_rdev_major && !x.stx_rdev_minor && !x.stx_size);
    CHECK(syscall(SYS_fstat, meta, (void *)1) == -1 && errno == EFAULT);
    char buf[1024];
    size_t used = 0;
    for (;;) {
        CHECK(used + 7 <= sizeof buf);
        ssize_t n = read(meta, buf + used, 7);
        CHECK(n >= 0 && n <= 7);
        if (!n) break;
        used += n;
    }
    CHECK(!close(meta) && used && !memchr(buf, 0, used));
    if (!projection(buf, used, pid)) {
        fputs("fdinfo projection mismatch\n", stderr);
        return 1;
    }
    return 0;
}

static int view(int dir, const char *name, int pid) {
    return read_view(openat(dir, name, O_RDONLY | O_NOCTTY | O_CLOEXEC), pid);
}

static int inspect(pid_t child, int fd, int gate[2], int guest) {
    CHECK(fd >= 0 && fcntl(fd, F_GETFD) == FD_CLOEXEC && identified(fd, child));
    int alias = dup(fd);
    CHECK(alias >= 0 && fcntl(alias, F_GETFD) == 0);
    int dir = open("/proc/self/fdinfo", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    CHECK(dir >= 0);
    char full[64], number[32], bad[32];
    snprintf(full, sizeof full, "/proc/self/fdinfo/%d", fd);
    snprintf(number, sizeof number, "%d", alias);
    if (view(AT_FDCWD, full, child) || view(dir, number, child)) return 1;

    /* Exercise the exact fdinfo path and open flags used by the service manager. */
    int high = fcntl(fd, F_DUPFD_CLOEXEC, 33);
    CHECK(high == 33 && identified(high, child));
    const char *path = "/proc/self/fdinfo/33";
    if (view(AT_FDCWD, path, child)) return 1;
    int snapshot = -1;
    if (guest) {
        CHECK(open(path, O_WRONLY) == -1 && errno == EACCES);
        CHECK(open(path, O_RDONLY | O_TRUNC) == -1 && errno == EACCES);
        CHECK(open(path, O_RDONLY | O_DIRECTORY) == -1 && errno == ENOTDIR);
        snapshot = open(path, O_RDONLY | O_NOCTTY | O_CLOEXEC);
        CHECK(snapshot >= 0);
    }
    CHECK(!close(high));
    MISSING(AT_FDCWD, path);

    const char *formats[] = {"0%d", "+%d", "-%d", "%dx"};
    for (size_t i = 0; i < sizeof formats / sizeof *formats; i++) {
        snprintf(bad, sizeof bad, formats[i], alias);
        MISSING(dir, bad);
    }
    snprintf(bad, sizeof bad, "%llu", 4294967296ULL + alias);
    MISSING(dir, bad);
    CHECK(!close(fd));
    MISSING(AT_FDCWD, full);
    CHECK(dup2(gate[0], fd) == fd);
    /* Form only exposes pidfds. Linux exposes the pipe but no pidfd identity. */
    if (guest) MISSING(AT_FDCWD, full);
    else if (view(AT_FDCWD, full, 0)) return 1;
    CHECK(!close(fd) && !close(gate[0]) && identified(alias, child));
    if (view(dir, number, child)) return 1;

    struct pollfd p = {.fd = alias, .events = POLLIN};
    CHECK(!poll(&p, 1, 0) && !close(gate[1]));
    gate[1] = -1;
    CHECK(poll(&p, 1, 5000) == 1 && p.revents == POLLIN);
    /* Read the zombie without consuming the wait notification. */
    if (view(dir, number, child)) return 1;
    CHECK(identified(alias, child));
    siginfo_t si = {0};
    CHECK(!waitid(P_PIDFD, alias, &si, WEXITED | WNOHANG));
    CHECK(si.si_signo == SIGCHLD && si.si_code == CLD_EXITED && si.si_pid == child && si.si_status == 31);
    if (view(dir, number, -1)) return 1;
    /* Form captures at open. Do not claim this for a Linux seq_file. */
    if (guest && read_view(snapshot, child)) return 1;
    struct info stale = {.mask = 1}, before = stale;
    CHECK(ioctl(alias, GET_INFO, &stale) == -1 && errno == ESRCH && !memcmp(&before, &stale, sizeof stale));
    CHECK(waitid(P_PIDFD, alias, &si, WEXITED | WNOHANG) == -1 && errno == ECHILD);
    CHECK(!close(alias) && !close(dir));
    return 0;
}

int main(int argc, char **argv) {
    int guest = argc == 2 && !strcmp(argv[1], "guest");
    int gate[2], fd = -1;
    CHECK((argc == 1 || guest) && !pipe2(gate, O_CLOEXEC));
    struct clone_args args = {.flags = CLONE_PIDFD, .pidfd = (uintptr_t)&fd, .exit_signal = SIGCHLD};
    pid_t child = syscall(SYS_clone3, &args, sizeof args);
    if (!child) {
        char c;
        _exit(!close(gate[1]) && read(gate[0], &c, 1) == 0 ? 31 : 92);
    }
    CHECK(child > 0);
    if (inspect(child, fd, gate, guest)) {
        /* Even a failed live check must release and reap only our own child. */
        if (gate[1] >= 0) close(gate[1]);
        for (int i = 0; i < 100; i++) {
            pid_t got = waitpid(child, NULL, WNOHANG);
            if (got == child || (got == -1 && errno == ECHILD)) return 1;
            poll(NULL, 0, 10);
        }
        fputs("child cleanup timed out\n", stderr);
        return 2;
    }
    puts("pidfd live=match dup=match invalid=ENOENT closed=ENOENT reused=absent");
    puts("zombie=match wait=31 reaped=-1/-1 ioctl=ESRCH wait=ECHILD");
    return 0;
}
'''


class PidFdInfo(unittest.TestCase):
    def native(self, source=PROBE, *, reject=False):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        env = dict(PATH='/usr/bin', LC_ALL='C', HOME=tmp.name, TMPDIR=tmp.name)
        pin = ['/usr/bin/taskset', '-c', str(min(os.sched_getaffinity(0)))]
        binary = work / 'pidfdinfo'
        subprocess.run([*pin, 'cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', binary],
                       input=source, text=True, cwd=work, env=env, check=True, timeout=30)
        result = subprocess.run([*pin, binary], cwd=work, env=env, text=True,
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
        expected = (1, '', 'fdinfo projection mismatch\n') if reject else (0, EXPECTED, '')
        self.assertEqual((result.returncode, result.stdout, result.stderr), expected)
        return binary, result.stdout

    def test_native(self):
        self.native()

    def test_rejections(self):
        for good, bad in (
            (r'Pid:\t%d', r'Pid: %d'),
            ('pid, pid);', 'pid, pid + 1);'),
            ('full, 0)', 'full, child)'),
            ('number, -1)', 'number, child)'),
        ):
            with self.subTest(change=bad):
                self.assertEqual(PROBE.count(good), 1)
                self.native(PROBE.replace(good, bad), reject=True)

    def test_guest(self):
        import test_machine
        binary, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                app = test_machine.FormApplications()
                self.addCleanup(app.doCleanups)
                app.setUp()
                app.args[1:] = [backend, '--report', '--memory', '512']
                app.elf('/pidfdinfo', binary)
                expected = test_machine.FormKernel.banner.decode() + output
                self.assertEqual(app.launch('/pidfdinfo', 'guest'), expected)


if __name__ == '__main__':
    unittest.main()
