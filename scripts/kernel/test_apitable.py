"""Private mount table: Linux cursor reference and paired implementation/CPS mutations."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
PROBE = r"""
#define _GNU_SOURCE
#include <fcntl.h>
#include <linux/mount.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/syscall.h>
#include <unistd.h>

#define CHECK(x) do { if (!(x)) { printf("failed line %d\n", __LINE__); return 1; } } while (0)
#define LIST(ids, n) syscall(SYS_listmount, &r, ids, (size_t)(n), dir)

int main(void) {
    int fd = open("/", O_PATH | O_DIRECTORY);
    CHECK(fd >= 0);
    struct mnt_id_req r = { .size = sizeof(r), .mnt_fd = fd, .param = STATMOUNT_MNT_BASIC };
    struct statmount st;
    CHECK(syscall(SYS_statmount, &r, &st, sizeof(st), STATMOUNT_BY_FD) == 0);
    CHECK(st.mask == r.param && st.mnt_id > 0x80000000);
    CHECK(close(fd) == 0);
    r.mnt_fd = 0;
    for (int explicit = 0; explicit <= 1; ++explicit) {
        r.mnt_id = explicit ? st.mnt_id : LSMT_ROOT;
        for (int dir = 0; dir <= 1; ++dir) {
            uint64_t ids[8], page[4];
            r.param = 0;
            int n = LIST(ids, 8);
            CHECK(n >= (explicit ? 0 : 1) && n <= 8);
            for (int i = 0; i < n; ++i) {
                CHECK(ids[i] > 0x80000000 && (!explicit || ids[i] != st.mnt_id));
                if (i) CHECK(dir ? ids[i] < ids[i-1] : ids[i] > ids[i-1]);
                r.param = ids[i];
                int want = n-i-1 < 3 ? n-i-1 : 3;
                page[want] = 17;
                CHECK(LIST(page, want) == want && page[want] == 17);
                for (int j = 0; j < want; ++j) CHECK(page[j] == ids[i+1+j]);
                if (n < 8 && i+1 == n) CHECK(LIST(page, 1) == 0);
            }
        }
    }
    return 0;
}
"""


class ApiTable(unittest.TestCase):
    def test_linux_reference(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            exe = Path(tmp) / 'apitable'
            subprocess.run(['cc', '-Wall', '-O2', '-x', 'c', '-', '-o', exe],
                           input=PROBE.encode(), check=True, timeout=30)
            subprocess.run([exe], cwd=tmp, check=True, timeout=15)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for name in ('Architecture', 'Mount', 'MountFlow', 'MountLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (name + '.form'), root / (name + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'

            def check():
                return subprocess.run([FORM, '--proof-frame', 'Mount.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, guard, change in (
                ('MtPath', 'apiZone path t 0', 'apiZone path t 1',
                 'apiZone path3 n (lit 0x0)', 'apiZone path3 n (lit 0x1)'),
                ('MtEdge', 'part = 1 - reset', 'part = 1 - n',
                 'sat (lit 0x1) reset', 'sat (lit 0x1) n'),
                ('MtDescriptor', 'id = t + 0x80000001', 'id = t + 0x80000002',
                 'plus t15 (lit 0x80000001)', 'plus t15 (lit 0x80000002)'),
                ('MtSelect', 'if id > 0x80000008 goto missing', 'if id > 0x80000009 goto missing',
                 'lt (lit 0x80000008) id', 'lt (lit 0x80000009) id'),
                ('MtSelect', 'call imageUid\nif t != 0 goto missing', 'call imageUid\nif t != 1 goto missing',
                 'eq uid (lit 0x0)\n      (stat', 'eq uid (lit 0x1)\n      (stat'),
                ('MtChildren', 'if t == 0 goto extended', 'if t == 1 goto extended',
                 'eq uid (lit 0x0)\n    (mtPage', 'eq uid (lit 0x1)\n    (mtPage'),
                ('MtPage', 'parent > 0x80000008', 'parent > 0x80000009',
                 'lt (lit 0x80000008) parent', 'lt (lit 0x80000009) parent'),
                ('MtParent', 'minor == 8 goto dev', 'minor == 5 goto dev',
                 'eq minor (lit 0x8) dev', 'eq minor (lit 0x5) dev'),
                ('MtFirst', 'id = 0x80000008', 'id = 0x80000007',
                 'mtResult (lit 0x0) (lit 0x80000008)', 'mtResult (lit 0x0) (lit 0x80000007)'),
                ('MtCursor', 'if t >= count goto publish', 'if t >= parent goto publish',
                 'lt (shr used (lit 0x3)) count', 'lt (shr used (lit 0x3)) parent'),
                ('MtCursor', 'if used >= 64', 'if used >= 72',
                 'lt used (lit 0x40)', 'lt used (lit 0x48)'),
                ('MtCursor', 'if id <= last goto advance', 'if id >= last goto advance',
                 'lt last id take skip', 'lt id last take skip'),
                ('MtCursor', 'if id >= last goto advance', 'if id <= last goto advance',
                 'lt id last take skip', 'lt last id take skip'),
                ('MtMember', 'if parent != t goto advance', 'if id != t goto advance',
                 'eq parent (plus p', 'eq id (plus p'),
                ('MtKeep', 'used = used + 8', 'used = used + 4',
                 'plus used (lit 0x8)', 'plus used (lit 0x4)'),
                ('MtStep', 'id = id - 1', 'id = id - 2',
                 'sat id (lit 0x1)', 'sat id (lit 0x2)'),
                ('MtPublish', 'userOk dst used 1', 'userOk dst used 0',
                 'userOk dst used (lit 0x1)', 'userOk dst used (lit 0x0)'),
                ('MtExtended', 'if id > 0x80000002 goto extended', 'if id > 0x80000003 goto extended',
                 'lt (lit 0x80000002) id\n    (mtExtra', 'lt (lit 0x80000003) id\n    (mtExtra'),
                ('MtSuper', 'want & 0x1047', 'want & 0x107f',
                 'band want (lit 0x1047)', 'band want (lit 0x107f)'),
                ('MtSuper', '0x63677270', '0x63677271', '0x63677270', '0x63677271'),
                ('MtPrivate', 'store32 p parent 60', 'store32 p minor 60',
                 'write32 p (lit 0x3c) parent', 'write32 p (lit 0x3c) minor'),
                ('MtPrivate', '0x121e1f1616121f10', '0x121e1e1616121f10',
                 '0x121e1f1616121f10', '0x121e1e1616121f10'),
                ('MtNamespace', 'store64 p 0x100000001 112\nsupport:', 'store64 p 0x100000002 112\nsupport:',
                 'write64 p (lit 0x70) (lit 0x100000001) next', 'write64 p (lit 0x70) (lit 0x100000002) next'),
                ('MtSupport', 'send:\nt = call mtCopy frame p', 'send:\nt = call mtCopy frame frame',
                 'let next := mtCopy frame p ret', 'let next := mtCopy frame frame ret'),
                ('MtSupport', 'store64 p 0x1047 144', 'store64 p 0x107f 144',
                 'write64 p (lit 0x90) (lit 0x1047)', 'write64 p (lit 0x90) (lit 0x107f)'),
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
