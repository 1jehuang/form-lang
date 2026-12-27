"""Bounded copy and extension mtime checks for ordinary writable files.

Native filesystems can tie adjacent timestamps. Before native success and refusal
controls only, backdate the destination instead of sleeping. Form must advance
strictly on consecutive successes without a reset, including in-place copies.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/sendfile.h>
#include <sys/stat.h>
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s errno=%d\n", __LINE__, #c, errno); return 1; } } while (0)
#define DENIED(c) CHECK((c) == -1 && errno == EBADF)
typedef struct timespec Stamp;
static int native;

static int observe(int fd, off_t size, Stamp *before, int changed) {
    struct stat st;
    CHECK(!fstat(fd, &st) && st.st_size == size);
    Stamp t = st.st_mtim;
    CHECK(t.tv_nsec >= 0 && t.tv_nsec < 1000000000);
    if (changed) {
        CHECK(t.tv_sec > before->tv_sec ||
              (t.tv_sec == before->tv_sec && t.tv_nsec > before->tv_nsec));
    } else {
        CHECK(t.tv_sec == before->tv_sec && t.tv_nsec == before->tv_nsec);
    }
    *before = t;
    return 0;
}

static int prepare(int fd, Stamp *before) {
    if (native) {
        Stamp times[] = {{0, UTIME_OMIT}, {123456789, 0}};
        struct stat st;
        CHECK(!futimens(fd, times) && !fstat(fd, &st));
        *before = st.st_mtim;
    }
    return 0;
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    native = !strcmp(argv[1], "native");
    CHECK(native || (!strcmp(argv[1], "guest") && !chdir("/tmp")));
    int a = open("input", O_CREAT|O_EXCL|O_RDWR, 0600);
    int b = open("output", O_CREAT|O_EXCL|O_RDWR, 0600);
    int ro = open("output", O_RDONLY), p[2];
    CHECK(a >= 0 && b >= 0 && ro >= 0 && !pipe(p));
    CHECK(write(a, "abcdef", 6) == 6);
    Stamp src = {0}, dst = {0};
    CHECK(!observe(a, 6, &src, 1) && !observe(b, 0, &dst, 1));
    off_t x = 0, y = 0;
    CHECK(!prepare(b, &dst));
    DENIED(copy_file_range(a, &x, ro, &y, 1, 0));
    CHECK(!observe(b, 0, &dst, 0));
    CHECK(!copy_file_range(a, &x, b, &y, 0, 0) && !observe(b, 0, &dst, 0));
    CHECK(!prepare(b, &dst));
    CHECK(copy_file_range(a, &x, b, &y, 4, 0) == 4 && x == 4 && y == 4);
    CHECK(!observe(b, 4, &dst, 1));
    y = 2;
    CHECK(!prepare(b, &dst));
    CHECK(copy_file_range(a, &x, b, &y, 2, 0) == 2 && x == 6 && y == 4);
    CHECK(!observe(b, 4, &dst, 1));
    char data[32];
    CHECK(pread(b, data, 4, 0) == 4 && !memcmp(data, "abef", 4));
    CHECK(!sendfile(b, a, &x, 1) && !observe(b, 4, &dst, 0));
    x = 2;
    CHECK(!prepare(b, &dst));
    DENIED(sendfile(ro, a, &x, 2));
    CHECK(!observe(b, 4, &dst, 0));
    CHECK(!prepare(b, &dst));
    CHECK(sendfile(b, a, &x, 2) == 2 && x == 4 && lseek(b, 0, SEEK_CUR) == 2);
    CHECK(!observe(b, 4, &dst, 1));
    CHECK(write(p[1], "XY", 2) == 2);
    CHECK(!prepare(b, &dst));
    DENIED(splice(p[0], NULL, ro, NULL, 2, SPLICE_F_NONBLOCK));
    CHECK(!observe(b, 4, &dst, 0));
    CHECK(!prepare(b, &dst));
    CHECK(splice(p[0], NULL, b, &y, 2, SPLICE_F_NONBLOCK) == 2 && y == 6);
    CHECK(!observe(b, 6, &dst, 1));
    CHECK(pread(b, data, 6, 0) == 6 && !memcmp(data, "cdefXY", 6));
    CHECK(!prepare(b, &dst));
    DENIED(fallocate(ro, 0, 0, 32));
    CHECK(!observe(b, 6, &dst, 0));
    // Form restores EOF on KEEP_SIZE. Native allocation metadata is FS-specific.
    CHECK(!fallocate(b, FALLOC_FL_KEEP_SIZE, 0, 32));
    if (!native) CHECK(!observe(b, 6, &dst, 0));
    CHECK(pread(b, data, sizeof data, 0) == 6);
    CHECK(!prepare(b, &dst));
    CHECK(!fallocate(b, 0, 0, 32) && !observe(b, 32, &dst, 1));
    CHECK(!fallocate(b, 0, 1, 2));
    if (!native) CHECK(!observe(b, 32, &dst, 0));
    CHECK(pread(b, data, sizeof data, 0) == 32 && !memcmp(data, "cdefXY", 6));
    for (int i = 6; i < 32; ++i) CHECK(data[i] == 0);
    CHECK(!observe(a, 6, &src, 0));
    CHECK(!close(p[0]) && !close(p[1]) && !close(ro) && !close(a) && !close(b));
    puts("copy mtime ok");
    return 0;
}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--kernel', type=Path)
    mode.add_argument('--selftest', action='store_true')
    args = parser.parse_args()
    if args.kernel and not args.kernel.is_absolute():
        parser.error('--kernel must be absolute')
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        binary = root / 'probe'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        subprocess.run(['cc', '-static', '-no-pie', '-O2', '-Wall', '-Wextra', '-Werror',
                        '-x', 'c', '-', '-o', binary], cwd=root, env=env,
                       input=PROBE.encode(), check=True, timeout=30)
        cmd = ([binary, 'native'] if args.selftest else
               [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '15000',
                '--elf', '/probe', binary, '--', '/probe', 'guest'])
        result = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=25)
        if (result.returncode, result.stdout, result.stderr) != (0, b'copy mtime ok\n', b''):
            raise RuntimeError((result.returncode, result.stdout, result.stderr))


if __name__ == '__main__':
    main()
