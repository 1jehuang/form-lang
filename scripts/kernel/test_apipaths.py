"""Private mount mutation checks. Use --native, --kvm or --tcg."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_apiprobe import BANNER, ENV, KERNEL, LOADER, archive, copy_public, run

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define DENY(x,e) CHECK((x) == -1 && errno == (e))
#define MOVE(a,b,f) renameat2(AT_FDCWD, a, AT_FDCWD, b, f)

static int payload(const char *name, char expected, int links) {
    struct stat st;
    char bytes[2];
    int fd = open(name, O_RDONLY);
    CHECK(fd >= 0 && !fstat(fd, &st) && st.st_nlink == links);
    CHECK(read(fd, bytes, sizeof(bytes)) == 1 && bytes[0] == expected && !close(fd));
    return 0;
}

static int put(const char *name, char value) {
    int fd = open(name, O_WRONLY|O_CREAT|O_EXCL, 0600);
    CHECK(fd >= 0 && write(fd, &value, 1) == 1 && !close(fd));
    return 0;
}

static int local(int corrupt) {
    struct stat a, b;
    CHECK(!put("a", 'A') && !put("b", 'B') && !link("a", "alias"));
    CHECK(!stat("a", &a) && !stat("alias", &b) && a.st_ino == b.st_ino);
    DENY(MOVE("a", "b", RENAME_NOREPLACE), EEXIST);
    CHECK(!payload("a", 'A', 2) && !payload("b", 'B', 1));
    CHECK(!MOVE("a", "b", RENAME_EXCHANGE));
    if (corrupt) {
        int fd = open("b", O_WRONLY);
        CHECK(fd >= 0 && write(fd, "!", 1) == 1 && !close(fd));
    }
    CHECK(!payload("a", 'B', 1) && !payload("b", 'A', 2) && !payload("alias", 'A', 2));
    CHECK(!unlink("alias") && !MOVE("b", "c", RENAME_NOREPLACE));
    CHECK(!rename("c", "a") && !payload("a", 'A', 1) && !unlink("a"));
    CHECK(!mkdir("x", 0700) && !mkdir("y", 0700) && !put("x/key", 'X') && !put("y/key", 'Y'));
    CHECK(!MOVE("x", "y", RENAME_EXCHANGE));
    CHECK(!payload("x/key", 'Y', 1) && !payload("y/key", 'X', 1));
    CHECK(!unlink("x/key") && !unlink("y/key") && !rmdir("x") && !rmdir("y"));
    return 0;
}

struct zone { const char *root, *dir, *file, *fresh; char tag; };
#define Z(p,t) {p, p "/case", p "/case/key", p "/fresh", t}
static const struct zone zones[] = {Z("tmp", 'T'), Z("run", 'R'), Z("dev/shm", 'S')};

static int cross(const struct zone *a, const struct zone *b) {
    struct stat st;
    DENY(link(a->file, b->fresh), EXDEV);
    DENY(rename(a->file, b->fresh), EXDEV);
    DENY(rename(a->dir, b->fresh), EXDEV);
    DENY(MOVE(a->file, b->file, RENAME_NOREPLACE), EXDEV);
    DENY(MOVE(a->dir, b->dir, RENAME_NOREPLACE), EXDEV);
    DENY(MOVE(a->file, b->file, RENAME_EXCHANGE), EXDEV);
    DENY(MOVE(a->dir, b->dir, RENAME_EXCHANGE), EXDEV);
    DENY(stat(b->fresh, &st), ENOENT);
    CHECK(!payload(a->file, a->tag, 1) && !payload(b->file, b->tag, 1));
    return 0;
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    if (strcmp(argv[1], "root")) {
        CHECK(!local(!strcmp(argv[1], "corrupt")));
    } else {
        CHECK(!getuid() && !chdir("/"));
        for (int i=0; i<3; ++i) {
            const struct zone *z = zones+i;
            CHECK(!mkdir(z->dir, 0700) && !chdir(z->dir) && !local(0) && !chdir("/"));
            CHECK(!put(z->file, z->tag));
        }
        for (int i=0; i<3; ++i) for (int j=0; j<3; ++j)
            if (i != j) CHECK(!cross(zones+i, zones+j));
        for (int i=0; i<3; ++i) CHECK(!unlink(zones[i].file) && !rmdir(zones[i].dir));
        struct stat st;
        DENY(open("sys/new", O_CREAT|O_WRONLY, 0600), EROFS);
        DENY(mkdir("sys/new", 0700), EROFS);
        DENY(stat("sys/new", &st), ENOENT);
        const char *roots[] = {"dev", "dev/shm", "run", "sys", "sys/fs/cgroup", "dev/pts"};
        for (int i=0; i<6; ++i) {
            CHECK(rmdir(roots[i]) == -1 && (errno == EBUSY || (i == 4 && errno == EROFS)));
            CHECK(!stat(roots[i], &st) && S_ISDIR(st.st_mode));
        }
        DENY(rename("run", "moved"), EBUSY);
        DENY(MOVE("run", "moved", RENAME_NOREPLACE), EBUSY);
        DENY(MOVE("run", "dev", RENAME_EXCHANGE), EBUSY);
        DENY(stat("moved", &st), ENOENT);
    }
    puts("apipaths:ok");
    return 37;
}
'''


class ApiPaths(unittest.TestCase):
    backend = None

    def test_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            for directory in ('lib64', 'usr/lib', 'proc', 'tmp'):
                (root / directory).mkdir(parents=True)
            copy_public(Path(LOADER), root / LOADER[1:])
            copy_public(Path('/usr/lib/libc.so.6'), root / 'usr/lib/libc.so.6')
            subprocess.run(['cc', '-O2', '-Wall', '-Werror', '-x', 'c', '-', '-o', root / 'init'],
                           input=PROBE.encode(), env=dict(ENV, TMPDIR=str(base)),
                           cwd=base, timeout=20, check=True)
            image = base / 'boot.cpio'
            archive(root, image)
            control = base / 'control'
            control.mkdir()
            self.assertEqual(run([root / 'init', 'native'], control, 10), (37, b'apipaths:ok\n', b''))
            self.assertEqual(list(control.iterdir()), [])
            code, out, err = run([root / 'init', 'corrupt'], control, 10)
            self.assertEqual((code, err), (1, b''))
            self.assertTrue(out.startswith(b'failed line '), out)
            self.assertEqual((control / 'alias').read_bytes(), b'!')
            if self.backend == '--native':
                return
            for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
                with self.subTest(backend=backend):
                    args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs', image,
                            '--root', '--', '/init', 'root']
                    self.assertEqual(run(args, base, 600),
                                     (37, BANNER + b'apipaths:ok\n\nForm Kernel: exit 0x25 \n', b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--native', '--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    ApiPaths.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
