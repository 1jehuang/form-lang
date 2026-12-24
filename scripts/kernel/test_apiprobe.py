"""Run python3 scripts/kernel/test_apiprobe.py --kvm (or --tcg)."""
import argparse
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_distro_boot import BANNER, ENV, KERNEL, LOADER, archive, copy_public

PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/mount.h>
#include <linux/openat2.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/statfs.h>
#include <sys/syscall.h>
#include <sys/sysmacros.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed %s line %d errno %d\n", path, __LINE__, errno); return 1; } } while (0)
#define BASE 0x80000001ULL
static const struct mount_spec {
    const char *path, *type;
    unsigned parent, magic, flags;
} mounts[] = {
    {"/", "tmpfs", 0, 0x1021994, 0},
    {"/proc", "proc", 0, 0x9fa0, 15},
    {"/dev", "tmpfs", 0, 0x1021994, 2},
    {"/dev/shm", "tmpfs", 2, 0x1021994, 6},
    {"/run", "tmpfs", 0, 0x1021994, 6},
    {"/sys", "tmpfs", 0, 0x1021994, 15},
    {"/sys/fs/cgroup", "cgroup2", 5, 0x63677270, 14},
    {"/dev/pts", "devpts", 2, 0x1cd1, 2},
};

static int traverse(const char *path, int crossing) {
    struct open_how how = {.flags = O_PATH, .resolve = RESOLVE_NO_XDEV};
    int fd = syscall(SYS_openat2, AT_FDCWD, path, &how, sizeof(how));
    if (crossing) CHECK(fd == -1 && errno == EXDEV);
    else CHECK(fd >= 0 && close(fd) == 0);
    return 0;
}

int main(int argc, char **argv) {
    const char *path = "/";
    CHECK(argc == 2);
    int root = !strcmp(argv[1], "root"), ordinary = !strcmp(argv[1], "ordinary");
    int guest = root || ordinary, count = root ? 8 : 2;
    uint64_t ids[9];
    struct mnt_id_req req = {.size = sizeof(req), .mnt_id = LSMT_ROOT};
    if (guest) {
        CHECK(getuid() == (root ? 0 : 1000));
        CHECK(syscall(SYS_listmount, &req, ids, 9, 0) == count);
    }
    FILE *info = fopen("/proc/self/mountinfo", "r");
    CHECK(info);
    char line[8192];
    unsigned seen = 0;
    while (fgets(line, sizeof(line), info)) {
        char point[256], base[256], opts[256], type[64];
        unsigned id, parent, maj, min;
        CHECK(sscanf(line, "%u %u %u:%u %255s %255s %255s", &id, &parent, &maj, &min, base, point, opts) == 7);
        int i = 0;
        while (i < count && strcmp(point, mounts[i].path)) ++i;
        if (i == count) { CHECK(!guest); continue; }
        const struct mount_spec *m = mounts+i;
        path = m->path;
        CHECK(!(seen & (1u << i)));
        seen |= 1u << i;
        char *sep = strstr(line, " - ");
        CHECK(sep && sscanf(sep+3, "%63s", type) == 1);
        if (guest) {
            CHECK(ids[i] == BASE+i && id == i+1 && parent == m->parent+1);
            CHECK(!maj && min == id && !strcmp(base, "/") && !strcmp(type, m->type));
            char expected[80];
            snprintf(expected, sizeof(expected), "%s%s%s%s,noatime", m->flags&1 ? "ro":"rw",
                     m->flags&2 ? ",nosuid":"", m->flags&4 ? ",nodev":"", m->flags&8 ? ",noexec":"");
            CHECK(!strcmp(opts, expected));
        }
        struct stat st;
        struct statx x;
        struct statfs fs;
        CHECK(stat(path, &st) == 0 && S_ISDIR(st.st_mode));
        CHECK(statfs(path, &fs) == 0);
        if (guest) CHECK(fs.f_type == m->magic && fs.f_flags == 1056+m->flags);
        if (!i && !strcmp(argv[1], "bad-device")) min++;
        // Btrfs subvolumes may expose a different st_dev from the superblock.
        if (guest || strcmp(type, "btrfs")) CHECK(major(st.st_dev) == maj && minor(st.st_dev) == min);
        CHECK(statx(AT_FDCWD, path, 0, STATX_BASIC_STATS|STATX_MNT_ID, &x) == 0);
        CHECK((x.stx_mask & STATX_MNT_ID) && x.stx_mnt_id == id);
        CHECK(x.stx_dev_major == major(st.st_dev) && x.stx_dev_minor == minor(st.st_dev) && x.stx_ino == st.st_ino);
        CHECK(x.stx_attributes & STATX_ATTR_MOUNT_ROOT);
        CHECK(statx(AT_FDCWD, path, 0, STATX_MNT_ID_UNIQUE, &x) == 0);
        CHECK(x.stx_mask & STATX_MNT_ID_UNIQUE);
        if (guest) CHECK(x.stx_mnt_id == ids[i]);
        req.mnt_id = x.stx_mnt_id;
        req.param = STATMOUNT_SB_BASIC | STATMOUNT_MNT_BASIC;
        struct statmount sm = {0};
        CHECK(syscall(SYS_statmount, &req, &sm, sizeof(sm), 0) == 0 && sm.mask == req.param);
        CHECK(sm.mnt_id == req.mnt_id && sm.mnt_id_old == id);
        CHECK(sm.sb_dev_major == maj && sm.sb_dev_minor == min && sm.sb_magic == fs.f_type);
        if (i && !strcmp(argv[1], "bad-edge")) parent++;
        if (guest || i) CHECK(sm.mnt_parent_id_old == parent);
        if (guest) CHECK(sm.mnt_parent_id == BASE+m->parent && sm.mnt_attr == 16+m->flags);
        CHECK(!traverse(path, i != 0));
    }
    CHECK(!ferror(info) && fclose(info) == 0 && seen == (1u << count)-1);
    if (ordinary) {
        for (int i=2; i<8; ++i) {
            path = mounts[i].path;
            struct statx x;
            if (statx(AT_FDCWD, path, 0, STATX_MNT_ID, &x)) CHECK(errno == ENOENT);
            else CHECK(x.stx_mnt_id == 1 && !(x.stx_attributes & STATX_ATTR_MOUNT_ROOT) && !traverse(path, 0));
        }
    }
    if (root) {
        path = "/run/probe";
        int fd = open(path, O_CREAT|O_EXCL|O_RDWR, 0600);
        struct stat st;
        struct statx x;
        CHECK(fd >= 0 && write(fd, "x", 1) == 1 && fstat(fd, &st) == 0 && minor(st.st_dev) == 5);
        CHECK(statx(AT_FDCWD, path, 0, STATX_MNT_ID, &x) == 0 && x.stx_mnt_id == 5);
        CHECK(!(x.stx_attributes & STATX_ATTR_MOUNT_ROOT) && !traverse(path, 1));
        CHECK(close(fd) == 0 && unlink(path) == 0);
    }
    printf("apiprobe:%s\n", argv[1]);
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


class ApiProbe(unittest.TestCase):
    backend = None

    def test_mounts(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            image = base / 'boot.cpio'
            stage(root)
            archive(root, image)
            self.assertEqual(run([root / 'init', 'native'], base, 10), (37, b'apiprobe:native\n', b''))
            for bad in ('bad-device', 'bad-edge'):
                code, out, err = run([root / 'init', bad], base, 10)
                self.assertEqual((code, err), (1, b''))
                self.assertTrue(out.startswith(b'failed '), out)
            for backend in ((self.backend,) if self.backend else ('--kvm', '--tcg')):
                for mode, flags in [('ordinary', []), ('root', ['--root'])]:
                    with self.subTest(backend=backend, mode=mode):
                        args = [KERNEL, backend, '--report', '--memory', '512', '--initramfs', image,
                                *flags, '--', '/init', mode]
                        self.assertEqual(run(args, base, 600),
                                         (37, BANNER + f'apiprobe:{mode}\n\nForm Kernel: exit 0x25 \n'.encode(), b''))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    backend = parser.add_mutually_exclusive_group(required=True)
    for flag in ('--kvm', '--tcg'):
        backend.add_argument(flag, dest='backend', action='store_const', const=flag)
    ApiProbe.backend = parser.parse_args().backend
    unittest.main(argv=[__file__])
