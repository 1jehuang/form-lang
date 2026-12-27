"""Incremental compiler freshness: zero-default mtimes cannot distinguish edits.

Native Linux may tie consecutive operations within one filesystem clock tick.
Only --selftest waits between mutations. Form must order even immediate edits.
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
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s errno=%d\n", __LINE__, #c, errno); return 1; } } while (0)

typedef struct timespec Stamp;
static int native;
static int later(Stamp x, Stamp y) {
    return x.tv_sec > y.tv_sec || (x.tv_sec == y.tv_sec && x.tv_nsec > y.tv_nsec);
}
static int same(Stamp x, Stamp y) {
    return x.tv_sec == y.tv_sec && x.tv_nsec == y.tv_nsec;
}
static int tick(void) {
    return native ? usleep(20000) : 0;
}

// All three views must agree, including when path is a second hard link.
static int observe(int fd, const char *path, off_t size, Stamp *stamp, int advance) {
    struct stat f, p;
    struct statx x;
    CHECK(!fstat(fd, &f) && !stat(path, &p));
    CHECK(!statx(AT_FDCWD, path, 0, STATX_BASIC_STATS, &x));
    CHECK((x.stx_mask & STATX_MTIME) && S_ISREG(f.st_mode));
    CHECK(f.st_size == size && p.st_size == size && x.stx_size == (unsigned long long)size);
    CHECK(same(f.st_mtim, p.st_mtim));
    CHECK(f.st_mtim.tv_sec == x.stx_mtime.tv_sec && f.st_mtim.tv_nsec == x.stx_mtime.tv_nsec);
    CHECK(f.st_mtim.tv_nsec >= 0 && f.st_mtim.tv_nsec < 1000000000);
    CHECK(advance ? later(f.st_mtim, *stamp) : same(f.st_mtim, *stamp));
    *stamp = f.st_mtim;
    return 0;
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    native = !strcmp(argv[1], "native");
    CHECK(native || (!strcmp(argv[1], "guest") && !chdir("/tmp")));
    const char *src = "source.rs", *alias = "source.link", *stage = "staged";
    Stamp t = {0};
    int fd = open(src, O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(fd >= 0 && !observe(fd, src, 0, &t, 1));
    CHECK(!tick() && write(fd, "one", 3) == 3);
    CHECK(!observe(fd, src, 3, &t, 1));
    CHECK(!link(src, alias) && !observe(fd, alias, 3, &t, 0));
    CHECK(!tick() && lseek(fd, 0, SEEK_SET) == 0 && write(fd, "two", 3) == 3);
    CHECK(!observe(fd, alias, 3, &t, 1));
    CHECK(!tick() && pwrite(fd, "T", 1, 0) == 1);
    CHECK(!observe(fd, src, 3, &t, 1) && !observe(fd, alias, 3, &t, 0));

    int ro = open(alias, O_RDONLY);
    char buf[3];
    CHECK(ro >= 0 && read(ro, buf, 3) == 3 && !memcmp(buf, "Two", 3));
    CHECK(!observe(fd, src, 3, &t, 0));
    CHECK(write(ro, "x", 1) == -1 && errno == EBADF);
    CHECK(!observe(ro, alias, 3, &t, 0) && !close(ro));
    CHECK(write(fd, "", 0) == 0 && !observe(fd, src, 3, &t, 0));
    CHECK(!tick() && !ftruncate(fd, 2) && !observe(fd, alias, 2, &t, 1));
    CHECK(!tick());
    int trunc = open(alias, O_WRONLY|O_TRUNC);
    CHECK(trunc >= 0 && !close(trunc) && !observe(fd, src, 0, &t, 1));

    // Replacing a name carries the staging file's time, not the old inode's.
    Stamp old = t;
    CHECK(!tick());
    int out = open(stage, O_CREAT|O_EXCL|O_RDWR, 0600);
    CHECK(out >= 0 && !observe(out, stage, 0, &t, 1));
    CHECK(!tick() && write(out, "new", 3) == 3 && !observe(out, stage, 3, &t, 1));
    CHECK(!rename(stage, src) && !observe(out, src, 3, &t, 0));
    CHECK(!observe(fd, alias, 0, &old, 0));
    Stamp times[2] = {{0, UTIME_OMIT}, {123456789, 987654321}};
    CHECK(!utimensat(AT_FDCWD, src, times, 0));
    CHECK(!observe(out, src, 3, &times[1], 0));
    CHECK(!close(out) && !close(fd) && !unlink(src) && !unlink(alias));
    puts("mtime ok");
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
        if (result.returncode, result.stdout, result.stderr) != (0, b'mtime ok\n', b''):
            raise RuntimeError((result.returncode, result.stdout, result.stderr))


if __name__ == '__main__':
    main()
