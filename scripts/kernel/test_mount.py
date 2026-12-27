"""Versioned mount discovery, overlap, iteration and coordinated control changes."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
KERNEL = HERE.parents[1] / '.lake/serverless/form-kernel'
PROBE = r"""
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <linux/mount.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed line %d errno %d\n", __LINE__, errno); return 1; } } while (0)
#define FAIL(x, e) CHECK((x) == -1 && errno == e)
#define STAT(n,f) syscall(SYS_statmount, &r, p, (size_t)(n), f)
#define LIST(n,f) syscall(SYS_listmount, &r, ids, (size_t)(n), f)

int main(int argc, char **argv) {
    const int guest = argc == 2;
    uint64_t ids[4] = {0}, mem[2048] = {0};
    struct statmount *p = (void *)mem;
    int fd = open("/", O_PATH|O_DIRECTORY);
    CHECK(fd >= 0);
    struct mnt_id_req r = { .size = sizeof(r), .mnt_fd = fd,
        .param = STATMOUNT_MNT_BASIC | STATMOUNT_MNT_NS_ID | STATMOUNT_MNT_POINT };
    CHECK(STAT(sizeof(mem), STATMOUNT_BY_FD) == 0 && p->mask == r.param);
    CHECK(p->size == 515 && p->mnt_point == 1 && !strcmp(p->str+p->mnt_point, "/"));
    uint64_t root = p->mnt_id, ns = p->mnt_ns_id;
    CHECK(root > 0x80000000 && ns && p->mnt_id_old);
    CHECK(close(fd) == 0);
    FAIL(STAT(sizeof(mem), STATMOUNT_BY_FD), EBADF);
    r.mnt_fd = 0;
    r.mnt_id = root;
    FAIL(STAT(512, STATMOUNT_BY_FD), EINVAL);
    r.mnt_ns_id = ns;
    FAIL(STAT(514, 0), EOVERFLOW);
    CHECK(STAT(515, 0) == 0 && p->size == 515 && p->mnt_id == root);
    r.param = STATMOUNT_SB_BASIC | STATMOUNT_MNT_BASIC;
    memset(mem, 0xa5, sizeof(mem));
    CHECK(STAT(64, 0) == 0 && p->size == 64 && p->mnt_id == root && mem[8] == 0xa5a5a5a5a5a5a5a5ULL);
    CHECK(STAT(0, 0) == 0);
    r.param = 0x127f;
    CHECK(STAT(sizeof(mem), 0) == 0 && p->mask == r.param && p->mnt_ns_id == ns);
    CHECK(p->mnt_root && p->mnt_point && p->fs_type && p->sb_source && p->size > 512);
    if (guest) {
        CHECK(p->size == 529 && root == 0x80000001 && p->mnt_parent_id == root);
        CHECK(p->mnt_id_old == 1 && p->mnt_parent_id_old == 1 && p->mnt_propagation == 0x40000 && p->mnt_attr == 16);
        CHECK(p->sb_dev_major == 0 && p->sb_dev_minor == 1 && p->sb_magic == 0x01021994);
        CHECK(!strcmp(p->str+p->fs_type, "tmpfs") && !strcmp(p->str+p->sb_source, "tmpfs"));
        CHECK(!strcmp(p->str+p->mnt_root, "/") && p->supported_mask == 0x127f);
    }
    fd = open("/proc/self/status", O_PATH);
    CHECK(fd >= 0);
    r.mnt_fd = fd;
    r.mnt_id = r.mnt_ns_id = 0;
    CHECK(STAT(sizeof(mem), STATMOUNT_BY_FD) == 0 && p->sb_magic == 0x9fa0);
    uint64_t child = p->mnt_id;
    CHECK(child > 0x80000000 && child != root && p->mnt_ns_id == ns);
    CHECK(!strcmp(p->str+p->fs_type, "proc") && !strcmp(p->str+p->mnt_point, "/proc"));
    CHECK(close(fd) == 0);
    r.mnt_fd = 0;
    r.mnt_id = child;
    r.mnt_ns_id = ns;
    if (guest) {
        FAIL(STAT(530, 0), EOVERFLOW);
        CHECK(STAT(531, 0) == 0 && p->size == 531 && p->mask == r.param);
        CHECK(p->mnt_id == 0x80000002 && child == p->mnt_id && p->mnt_parent_id == root);
        CHECK(p->mnt_id_old == 2 && p->mnt_parent_id_old == 1 && p->mnt_attr == 31);
        CHECK(p->sb_dev_major == 0 && p->sb_dev_minor == 2 && p->sb_flags == 1);
        CHECK(!strcmp(p->str+p->mnt_root, "/") && !strcmp(p->str+p->sb_source, "proc"));
    }
    r.mnt_id = root;
    r.size = 24;
    r.param = STATMOUNT_MNT_BASIC;
    memcpy(mem, &r, sizeof(r));
    CHECK(syscall(SYS_statmount, mem, mem, sizeof(mem), 0) == 0 && p->mnt_id == root);
    r.size = 23;
    FAIL(STAT(512, 0), EINVAL);
    r.size = 4097;
    FAIL(STAT(512, 0), E2BIG);
    r.size = 40;
    memcpy(mem, &r, sizeof(r));
    mem[4] = 0x0100000000000000ULL;
    FAIL(syscall(SYS_statmount, mem, ids, sizeof(ids), 0), E2BIG);
    mem[4] = 0;
    CHECK(syscall(SYS_statmount, mem, ids, sizeof(ids), 0) == 0);
    r.size = 24;
    r.mnt_id = 0x80000000;
    FAIL(STAT(512, 0), EINVAL);
    r.param = 0;
    FAIL(LIST(1, 0), EINVAL);
    r.mnt_id = LSMT_ROOT;
    FAIL(LIST(1, 2), EINVAL);
    FAIL(LIST(1000001, 0), EOVERFLOW);
    FAIL(syscall(SYS_listmount, &r, NULL, 1, 0), EFAULT);
    CHECK(LIST(0, 0) == 0);
    r.param = 1;
    FAIL(LIST(1, 0), EINVAL);
    for (int dir=0; dir<=1; ++dir) {
        r.param = 0;
        ids[1] = 17;
        CHECK(LIST(1, dir) == 1 && ids[1] == 17);
        r.param = ids[0];
        CHECK(r.param > 0x80000000 && (!guest || r.param == (dir ? child : root)));
        int n = LIST(1, dir);
        CHECK(n == 0 || (n == 1 && (dir ? ids[0] < r.param : ids[0] > r.param)));
        if (guest) {
            CHECK(n == 1 && ids[0] == (dir ? root : child));
            r.param = ids[0];
            CHECK(LIST(1, dir) == 0);
            r.param = 0;
            ids[2] = 19;
            CHECK(LIST(4, dir) == 2 && ids[2] == 19);
            CHECK(ids[0] == (dir ? child : root) && ids[1] == (dir ? root : child));
            r.param = UINT64_MAX;
            CHECK(LIST(4, dir) == (dir ? 2 : 0));
        }
    }
    r.param = 0;
    r.mnt_id = root;
    int n = LIST(4, 0);
    CHECK(n >= 0 && n <= 4 && (!guest || (n == 1 && ids[0] == child)));
    for (int i=0; i<n; ++i) CHECK(ids[i] != root);
    if (guest) {
        CHECK(LIST(4, 1) == 1 && ids[0] == child);
        r.param = child;
        CHECK(LIST(4, 1) == 0 && LIST(4, 0) == 0);
        r.param = 0;
        r.mnt_id = child;
        CHECK(LIST(4, 0) == 0 && LIST(4, 1) == 0);
        r.mnt_id++;
        FAIL(LIST(4, 0), ENOENT);
        FAIL(STAT(512, 0), ENOENT);
    }
    puts("root handles, sized snapshots and cursors ok");
    return 0;
}
"""


class Mount(unittest.TestCase):
    def probe(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        binary = Path(tmp.name) / 'mount'
        subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', binary],
                       input=PROBE.encode(), check=True, timeout=30)
        return binary

    def native(self):
        exe = self.probe()
        result = subprocess.run([exe], cwd=exe.parent, capture_output=True, timeout=15)
        self.assertEqual((result.returncode, result.stdout), (0, b'root handles, sized snapshots and cursors ok\n'),
                         result.stderr)
        return exe, result.stdout

    def test_native(self):
        self.native()

    def test_guest(self):
        exe, output = self.native()
        for backend in ('--kvm', '--tcg'):
            with self.subTest(backend=backend):
                r = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                    '--elf', '/mount', exe, '--', '/mount', 'guest'],
                                   cwd=exe.parent, stdin=subprocess.DEVNULL,
                                   capture_output=True, timeout=45)
                self.assertEqual((r.returncode, r.stdout),
                                 (0, b'Form Kernel: x86_64\n' + output + b'\nForm Kernel: exit 0x0 \n'),
                                 r.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for peer in HERE.glob('*.form'):
                shutil.copyfile(peer, root / peer.name)
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Mount.form', frame],
                                      cwd=root, capture_output=True, timeout=600)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('MtSnapshot', 'if size < 24 goto bad', 'if size < 23 goto bad',
                 'lt size5 (lit 0x18)', 'lt size5 (lit 0x17)'),
                ('MtSnapshot', 'call kCopy p req 32', 'call kCopy p req size',
                 'kCopy mtReq req (lit 0x20)', 'kCopy mtReq req size5'),
                ('MtAdmit', 'call mtQuery frame nr flags', 'call mtQuery frame nr nr',
                 'mtQuery frame nr flags (fun', 'mtQuery frame nr nr (fun'),
                ('MtAppend', 'if n > 526 goto bad', 'if n > 537 goto bad',
                 'lt (lit 0x20e) n4', 'lt (lit 0x219) n4'),
                ('MtAppend', 'store32 slot t', 'store32 slot n',
                 'write32 slot (lit 0x0) (sat n4 (lit 0x200))', 'write32 slot (lit 0x0) n4'),
                ('MtSpace', 'if n > 512 goto overflow', 'if n > 513 goto overflow',
                 'lt (lit 0x200) n4', 'lt (lit 0x201) n4'),
                ('MtTransfer', 'userOk dst n 1', 'userOk dst n 0',
                 'userOk dst n (lit 0x1)', 'userOk dst n (lit 0x0)'),
                ('MtPath', 'call nsInside dir path', 'call nsInside dir node',
                 'nsInside nsProc path3', 'nsInside nsProc node'),
                ('MtChildren', 'if parent == 0x80000002 goto empty', 'if parent == 0x80000003 goto empty',
                 'eq parent (lit 0x80000002)', 'eq parent (lit 0x80000003)'),
                ('MtNext', 'if last >= 0x80000002 goto empty', 'if last >= 0x80000003 goto empty',
                 'lt last (lit 0x80000002)', 'lt last (lit 0x80000003)'),
                ('MtOrder', 'call mtShow dst count child root', 'call mtShow dst count child child',
                 'mtShow dst count child root', 'mtShow dst count child child'),
                ('MtPresent', 'if count == 0 goto empty', 'if count == 5 goto empty',
                 'eq count (lit 0x0)', 'eq count (lit 0x5)'),
                ('MtPair', 'call userOk dst 16 1', 'call userOk dst 8 1',
                 'userOk dst (lit 0x10)', 'userOk dst (lit 0x8)'),
                ('MtPair', 'store64 dst b 8', 'store64 dst b 0',
                 'write64 dst (lit 0x8) b', 'write64 dst (lit 0x0) b'),
                ('MtRoot', 'store64 dst a\nreturn 1', 'store64 dst 1\nreturn 1',
                 'write64 dst (lit 0x0) a\n    (ret (lit 0x1))', 'write64 dst (lit 0x0) (lit 0x1)\n    (ret (lit 0x1))'),
                ('MtEdge', 'part = which & 256', 'part = which & 512',
                 'band which (lit 0x100)', 'band which (lit 0x200)'),
                ('MtEdge', 'n < 5 goto clear', 'n < 4 goto clear',
                 'lt n five pass', 'lt n (lit 0x4) pass'),
                ('MtEdge', 'part != 0x6f72702f', 'part != 0x6f72702e',
                 'eq prefix (lit 0x6f72702f)', 'eq prefix (lit 0x6f72702e)'),
                ('MtEdge', 'part = load8 path 4', 'part = load8 path 5',
                 'read8 path (lit 0x4)', 'read8 path (lit 0x5)'),
                ('MtEdge', 'if n == 5 goto edge', 'if n == 4 goto edge',
                 'eq n five cross', 'eq n (lit 0x4) cross'),
                ('MtEdge', 'reset == 0 goto clear\npart = load8 path 5',
                 'reset == 1 goto clear\npart = load8 path 5',
                 'eq reset z pass below', 'eq reset (lit 0x1) pass below'),
                ('MtEdge', 'part != 47 goto clear', 'part != 46 goto clear',
                 'eq sep (lit 0x2f) cross', 'eq sep (lit 0x2e) cross'),
                ('MtAttached', 'if p != 1 goto absent', 'if p != 0 goto absent',
                 'eq live one', 'eq live z'),
                ('MtAttached', 'if p == 0 goto absent', 'if p != 0 goto absent',
                 'eq map z no root', 'eq map z root no'),
                ('MtAttached', 'call imageUid\nif p != 0 goto absent', 'call imageUid\nif p != 1 goto absent',
                 'eq uid z hidden no', 'eq uid one hidden no'),
                ('MtAttached', 'load64 p 8\nif p != 0 goto absent', 'load64 p 8\nif p != 1 goto absent',
                 'eq shift z (ret one) no', 'eq shift one (ret one) no'),
                ('MtPath', 't = t * 24', 't = t * 23',
                 'mul a (lit 0x18)', 'mul a (lit 0x17)'),
                ('MtOriginId', 'if index == 24 goto disk', 'if index == 23 goto disk',
                 'eq index (lit 0x18)', 'eq index (lit 0x17)'),
                ('MtDiskChoice', 'if id == 0x80000019 goto disk', 'if id == 0x80000018 goto disk',
                 'eq id (lit 0x80000019) (mtDisk', 'eq id (lit 0x80000018) (mtDisk'),
                ('MtCursor', 'if used >= 200 goto publish', 'if used >= 192 goto publish',
                 'lt used (lit 0xc8)', 'lt used (lit 0xc0)'),
                ('MtStep', 'if id == 0x80000019 goto publish', 'if id == 0x80000018 goto publish',
                 'eq id (lit 0x80000019) done', 'eq id (lit 0x80000018) done'),
                ('MtSpace', 'if n > 543 goto overflow', 'if n > 544 goto overflow',
                 'lt (lit 0x21f) n4', 'lt (lit 0x220) n4'),
                ('MtBoundary', 'if n < 8 goto clear', 'if n < 7 goto clear',
                 'lt n (lit 0x8) pass', 'lt n (lit 0x7) pass'),
                ('MtBoundary', 't != 0x747369737265702f', 't != 0x747369737265702e',
                 'eq x (lit 0x747369737265702f)', 'eq x (lit 0x747369737265702e)'),
                ('MtBoundary', 't = load8 path 8', 't = load8 path 7',
                 'read8 path (lit 0x8)', 'read8 path (lit 0x7)'),
                ('MtBoundary', 'if t != 47 goto clear', 'if t != 46 goto clear',
                 'eq x (lit 0x2f) check pass', 'eq x (lit 0x2e) check pass'),
                ('MtEdge', 'call mtBoundary path n reset', 'call mtBoundary path n 0',
                 'mtBoundary path n reset (fun', 'mtBoundary path n z (fun'),
                ('MtIdentity', 'store64 p 31 64', 'store64 p 23 64',
                 'write64 p (lit 0x40) (lit 0x1f)', 'write64 p (lit 0x40) (lit 0x17)'),
            ):
                with self.subTest(law=law, old=old):
                    profile.write_bytes(pinned)
                    for name, before, after in (('Mount.form', old, new), ('MountFlow.form', guard, change)):
                        text = (HERE / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module Mount [0-9a-f]{64}$',
                                             b'module Mount ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    self.assertEqual(rejected.stderr, f'declaration {law} failed type checking\n'.encode())
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
