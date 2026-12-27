"""Explicit read-only /opt in a launcher newc image, without --root.

--selftest checks C syntax and archive layout only. The default guest UID and
synthetic inode ownership are Form semantics, not native filesystem tests.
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
#include <unistd.h>
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "line %d: %s errno=%d\n", __LINE__, #c, errno); return 1; } } while (0)

static int inspect(const char *path, mode_t mode, uid_t owner) {
    struct stat p, f;
    struct statx x;
    CHECK(!stat(path, &p));
    int fd = open(path, O_RDONLY);
    CHECK(fd >= 0 && !fstat(fd, &f) && !close(fd));
    CHECK(!statx(AT_FDCWD, path, 0, STATX_BASIC_STATS, &x));
    unsigned mask = STATX_TYPE|STATX_MODE|STATX_UID|STATX_GID;
    CHECK((x.stx_mask & mask) == mask);
    CHECK(p.st_mode == mode && f.st_mode == mode && x.stx_mode == mode);
    CHECK(p.st_uid == owner && f.st_uid == owner && x.stx_uid == owner);
    CHECK(p.st_gid == owner && f.st_gid == owner && x.stx_gid == owner);
    return 0;
}

static int immutable(const char *path, const char *text, mode_t mode, uid_t uid) {
    CHECK(!inspect(path, S_IFREG | mode, uid));
    CHECK(open(path, O_WRONLY) == -1 && errno == EROFS);
    int fd = open(path, O_RDONLY);
    char buf[32];
    CHECK(fd >= 0 && read(fd, buf, sizeof buf) == (ssize_t)strlen(text));
    CHECK(!memcmp(buf, text, strlen(text)) && !close(fd));
    return 0;
}

int main(int argc, char **argv) {
    CHECK(argc == 2 && getuid() == 1000 && geteuid() == 1000);
    int sealed = !strcmp(argv[1], "sealed"), plain = !strcmp(argv[1], "plain");
    CHECK(sealed || plain || !strcmp(argv[1], "legacy"));
    uid_t owner = sealed ? 0 : 1000;
    CHECK(!inspect("/", S_IFDIR|0755, owner));
    CHECK(!inspect("/probe", S_IFREG|0555, 1000));
    struct stat st;
    if (plain) {
        CHECK(stat("/opt", &st) == -1 && errno == ENOENT);
    } else {
        CHECK(!inspect("/opt", S_IFDIR|(sealed ? 0555 : 0755), owner));
        CHECK(!inspect("/opt/public", S_IFDIR|0555, owner));
        CHECK(!immutable("/opt/public/info", "public\n", 0444, owner));
        CHECK(!immutable("/opt/public/tool", "fixture\n", 0555, owner));
        if (sealed) {
            CHECK(mkdir("/opt/new", 0700) == -1);
            CHECK(stat("/opt/new", &st) == -1 && errno == ENOENT);
            CHECK(mkdir("/opt/public/new", 0700) == -1);
            CHECK(stat("/opt/public/new", &st) == -1 && errno == ENOENT);
        }
    }
    CHECK(!mkdir("/tmp/work", 0700));
    CHECK(!inspect("/tmp/work", S_IFDIR|0700, 1000));
    int fd = open("/tmp/work/output", O_RDWR|O_CREAT|O_EXCL, 0600);
    CHECK(fd >= 0 && write(fd, "ok", 2) == 2 && !close(fd));
    CHECK(!inspect("/tmp/work/output", S_IFREG|0600, 1000));
    fd = open("/tmp/work/output", O_RDWR);
    char buf[2];
    CHECK(fd >= 0 && read(fd, buf, 2) == 2 && !memcmp(buf, "ok", 2));
    CHECK(write(fd, "!", 1) == 1 && !close(fd));
    CHECK(getuid() == 1000 && geteuid() == 1000);
    puts(argv[1]);
    return 0;
}
'''


def archive(case, binary):
    # Parent first: implicit /opt is not the explicit 0555 boot declaration.
    entries = [('probe', 0o100555, binary)]
    if case != 'plain':
        entries.extend([('opt', 0o40555 if case == 'sealed' else 0o40755, b''),
                        ('opt/public', 0o40555, b''),
                        ('opt/public/info', 0o100444, b'public\n'),
                        ('opt/public/tool', 0o100555, b'fixture\n')])
    entries.append(('TRAILER!!!', 0, b''))
    image = bytearray()
    for ino, (path, mode, data) in enumerate(entries, 1):
        name = path.encode() + b'\0'
        fields = (ino, mode, 0, 0, 1, 0, len(data), 0, 0, 0, 0, len(name), 0)
        image.extend(b'070701' + b''.join(b'%08X' % n for n in fields) + name)
        image.extend(bytes(-len(image) % 4))
        image.extend(data)
        image.extend(bytes(-len(image) % 4))
    return image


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
        probe, image = root / 'probe', root / 'probe.cpio'
        env = {'PATH': '/usr/bin:/bin', 'TMPDIR': str(root)}
        flags = ['-fsyntax-only'] if args.selftest else ['-static', '-no-pie', '-o', probe]
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', *flags, '-x', 'c', '-'],
                       input=PROBE.encode(), env=env, cwd=root, check=True, timeout=30)
        binary = b'probe' if args.selftest else probe.read_bytes()
        for case in ('plain', 'legacy', 'sealed'):
            data = archive(case, binary)
            if args.selftest:
                if len(data) % 4 or data.count(b'070701') != (2 if case == 'plain' else 6):
                    raise AssertionError(case)
                continue
            image.write_bytes(data)
            cmd = [args.kernel, '--kvm', '--memory', '256', '--wall-ms', '15000',
                   '--initramfs', image, '--', '/probe', case]
            r = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                               capture_output=True, timeout=25)
            if (r.returncode, r.stdout, r.stderr) != (0, case.encode()+b'\n', b''):
                raise RuntimeError((case, r.returncode, r.stdout, r.stderr))


if __name__ == '__main__':
    main()
