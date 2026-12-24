"""Native cgroup task ABI and repinned procedure/flow rejection controls."""
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unittest


SRC = Path(__file__).resolve().parent
FORM = SRC.parents[1] / 'form'

PROBE = r'''
#include <stdint.h>
#include <string.h>
#include <stdlib.h>

typedef uintptr_t W;
extern W cgHome(W), cgLive(W), cgLeader(W), cgMove(W, W, W);
static W tasks[256][1024], saved[256][1024];
static W self, uid, base, size, checked;
#define CHECK(e) do { if (!(e)) abort(); } while (0)
W fk_0_imageUid(void) { return uid; }
W fk_0_taskSelf(void) { return self; }
W fk_1_taskAt(W i) { CHECK(i < 256); return (W)tasks[i]; }
W fk_3_userOk(W p, W n, W writing) {
    ++checked;
    CHECK(!writing);
    return p == base && n == size && p > 1;
}
static void transfer(W key, const char *s, W n, long want, int slot, int checks) {
    base = (W)s;
    size = n;
    checked = 0;
    memcpy(saved, tasks, sizeof tasks);
    CHECK(cgMove(key, base, n) == (W)want);
    CHECK(checked == (W)checks);
    if (slot >= 0) {
        CHECK(want == (long)n);
        saved[slot][1496 / 8] = key;
        CHECK(cgHome((W)tasks[slot]) == key);
    }
    CHECK(!memcmp(saved, tasks, sizeof tasks));
}
int main(void) {
    W root = (W)tasks[0], child = (W)tasks[255];
    self = (W)tasks[8];
    tasks[0][0] = 5; tasks[0][1] = 1; tasks[0][2] = root;
    tasks[8][0] = 3; tasks[8][1] = 27; tasks[8][2] = root;
    tasks[255][0] = 1; tasks[255][1] = 2147483647; tasks[255][2] = child;
    CHECK(!cgLive(0) && !cgLive(self) && cgLive(root) && cgLive(child));
    CHECK(cgLeader(0) == root && cgLeader(1) == root && cgLeader(27) == root);
    CHECK(!cgHome(root) && !cgLeader(28));
    transfer(91, "0\n", 2, 2, 0, 1);
    /* Same bank extent as the process branch in Clone. */
    memcpy(tasks[255] + 128, tasks[0] + 128, 7168);
    CHECK(cgHome(child) == 91);
    transfer(0, "27", 2, 2, 0, 1);
    CHECK(cgHome(child) == 91);
    transfer(123, "2147483647\n", 11, 11, 255, 1);
    transfer(55, "0000000001", 10, 10, 0, 1);
    transfer(88, "42", 2, -3, -1, 1);
    transfer(88, "", 0, -22, -1, 0);
    transfer(88, "00000000000\n", 12, -22, -1, 0);
    transfer(88, "0\0", 2, -22, -1, 1);
    const char *bad[] = {"-1", "+1", " 1", "1 ", "1\r\n", "\n", "0\n0", "0\n\n",
                         "2147483648", "9999999999", "00000000000", ":", "/", "\xff"};
    for (unsigned i = 0; i < sizeof bad / sizeof *bad; ++i)
        transfer(88, bad[i], strlen(bad[i]), -22, -1, 1);
    transfer(88, (const char *)1, 1, -14, -1, 1);
    transfer(~(W)0, "1", 1, -22, -1, 0);
    uid = 1000;
    transfer(88, "1", 1, -1, -1, 0);
    uid = 0;
    tasks[0][0] = 4;
    CHECK(!cgLive(root) && !cgLeader(27));
    transfer(88, "0", 1, -3, -1, 1);
    tasks[0][0] = 1;
    tasks[8][0] = 4;
    tasks[8][2] = 1;  /* stale pointer must not be followed */
    transfer(88, "27", 2, -3, -1, 1);
    tasks[8][0] = 0;
    transfer(88, "27", 2, -3, -1, 1);
    self = 0;
    CHECK(!cgLeader(0));
}
'''


class GroupTask(unittest.TestCase):
    def test_native(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'probe.c').write_text(PROBE)
            subprocess.run([FORM, '--assembly', 'GroupTask.form', root / 'task.s'],
                           cwd=SRC, check=True, stdout=subprocess.PIPE, timeout=30)
            subprocess.run(['cc', '-Wall', '-Wextra', '-Werror', '-Wl,-z,noexecstack',
                            'probe.c', 'task.s', '-o', 'probe'], cwd=root, check=True, timeout=30)
            subprocess.run([root / 'probe'], cwd=root, check=True, timeout=10)

    def test_repinned(self):
        cases = (
            # A redundant byte fetch preserves the pure projection, not the frame law.
            ('Frame', 'x = load8 p', 'x = load8 p\nx = load8 p',
             'read8 (plus buf i) z (fun (x : V) =>',
             'read8 (plus buf i) z (fun (unused : V) => read8 (plus buf i) z (fun (x : V) =>'),
            ('Home', 'load64 g 1496', 'load64 g 1488', '0x5d8) ret', '0x5d0) ret'),
            ('Live', 'x != t goto no', 'x == t goto no',
             'eq g t (ret (lit 0x1)) no', 'eq g t no (ret (lit 0x1))'),
            ('Resolve', 'x == 4 goto no\ng =', 'x == 5 goto no\ng =',
             '0x4) no\n    (read64 t (lit 0x10) (fun (g : V) => live',
             '0x5) no\n    (read64 t (lit 0x10) (fun (g : V) => live'),
            ('Initial', 'if pid != 0', 'if pid != 1', 'eq pid (lit 0x0)', 'eq pid (lit 0x1)'),
            ('Slot', 'i >= 256', 'i >= 255', 'lit 0x100', 'lit 0xff'),
            ('Access', 'userOk buf n 0', 'userOk buf n 1', 'valid buf n z', 'valid buf n (lit 0x1)'),
            ('Access', 'x != 0 goto denied', 'x != 1 goto denied', 'eq u z', 'eq u (lit 0x1)'),
            ('Publish', 'pid > 0x7fffffff', 'pid > 0xffffffff', '0x7fffffff', '0xffffffff'),
            ('Publish', 'g == 0 goto missing', 'g == 1 goto missing', 'eq g z', 'eq g one'),
            ('Publish', 'store64 g key 1496', 'store64 g key 1488', '0x5d8) key', '0x5d0) key'),
            ('Publish', 'return 0xfffffffffffffffd', 'return 0', 'lit 0xfffffffffffffffd', 'lit 0x0'),
        )
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ('Words', 'Architecture', 'GroupTask', 'GroupTaskFlow', 'GroupTaskLaw'):
                shutil.copyfile(SRC / (name + '.form'), root / (name + '.form'))
            frame = root / 'frame'
            profile = root / 'Architecture.form'
            original = profile.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'GroupTask.form', frame], cwd=root,
                                      capture_output=True, text=True, timeout=30)

            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for law, old, new, plan, change in cases:
                with self.subTest(change=new):
                    profile.write_text(original)
                    for name, before, after in (('GroupTask.form', old, new),
                                                ('GroupTaskFlow.form', plan, change)):
                        text = (SRC / name).read_text()
                        self.assertEqual(text.count(before), 1)
                        (root / name).write_text(text.replace(before, after))
                    if law == 'Frame':
                        flow = root / 'GroupTaskFlow.form'
                        flow.write_text(flow.read_text().rstrip() + ')\n')
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(r'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(r'(?m)^module GroupTask [0-9a-f]{64}$',
                                             'module GroupTask ' + digest[1], original)
                    self.assertEqual(count, 1)
                    profile.write_text(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1)
                    self.assertEqual(rejected.stderr, f'declaration Cg{law}Checked failed type checking\n')
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
