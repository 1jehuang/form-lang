"""SysV queue ABI, using only queues created exclusively by this probe."""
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
PROBE = r'''
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/msg.h>
#include <sys/wait.h>
#include <unistd.h>

struct packet { long type; char data[8192]; };
static struct packet m = {5, "hello"}, out;
#define CHECK(expr) do { if (!(expr)) { rc = __LINE__; goto cleanup; } } while (0)
#define ERROR(expr, code) CHECK((expr) == -1 && errno == (code))
int main(void) {
    int rc = 0, status, ro = -1;
    key_t key = 0x62000000 | (getpid() & 0xffffff);
    int q = msgget(key, IPC_CREAT | IPC_EXCL | 0600);
    if (q < 0) return 1;
    CHECK(msgget(key, 0600) == q);
    ERROR(msgget(key, IPC_CREAT | IPC_EXCL), EEXIST);
    ro = msgget(IPC_PRIVATE, 0400);
    CHECK(ro >= 0 && ro != q);
    ERROR(msgsnd(ro, &m, 0, IPC_NOWAIT), EACCES);
    ERROR(msgrcv(ro, &out, 0, 0, IPC_NOWAIT), ENOMSG);
    ERROR(msgsnd(q, (void *)1, 1, 0), EFAULT);
    ERROR(msgsnd(q, &m, 8193, 0), EINVAL);
    m.type = 0;
    ERROR(msgsnd(q, &m, 0, 0), EINVAL);
    m.type = -1;
    ERROR(msgsnd(q, &m, 0, 0), EINVAL);
    m.type = 5;
    CHECK(!msgsnd(q, &m, 5, 0));
    m.type = 2;
    CHECK(!msgsnd(q, &m, 4, 0));
    m.data[0] = 'x';
    CHECK(!msgsnd(q, &m, 3, 0));
    ERROR(msgrcv(q, &out, 1, -5, IPC_NOWAIT), E2BIG);
    CHECK(msgrcv(q, &out, 2, -5, MSG_NOERROR | IPC_NOWAIT) == 2);
    CHECK(out.type == 2 && out.data[0] == 'h' && out.data[1] == 'e');
    CHECK(msgrcv(q, &out, 5, 5, MSG_EXCEPT | IPC_NOWAIT) == 3);
    CHECK(out.type == 2 && out.data[0] == 'x');
    ERROR(msgrcv(q, (void *)1, 5, 5, IPC_NOWAIT), EFAULT);
    ERROR(msgrcv(q, &out, 5, 0, IPC_NOWAIT), ENOMSG);
    CHECK(!msgsnd(q, &m, 8192, 0));
    CHECK(!msgsnd(q, &m, 8192, 0));
    ERROR(msgsnd(q, &m, 1, IPC_NOWAIT), EAGAIN);
    pid_t child = fork();
    CHECK(child >= 0);
    if (!child) {
        if (msgget(key, 0600) != q) _exit(1);
        if (msgrcv(q, &out, 8192, 0, 0) != 8192) _exit(2);
        if (msgrcv(q, &out, 1, 7, 0) != 1 || out.data[0] != 'z') _exit(3);
        m.type = 8;
        _exit(msgsnd(q, &m, 0, 0) != 0);
    }
    m.type = 7;
    m.data[0] = 'z';
    CHECK(!msgsnd(q, &m, 1, 0));
    CHECK(msgrcv(q, &out, 0, 8, 0) == 0 && out.type == 8);
    CHECK(waitpid(child, &status, 0) == child && status == 0);
    CHECK(!msgctl(q, IPC_RMID, NULL));
    int old = q;
    q = -1;
    ERROR(msgget(key, 0), ENOENT);
    q = msgget(key, IPC_CREAT | IPC_EXCL | 0600);
    CHECK(q >= 0 && q != old);
    ERROR(msgrcv(old, &out, 1, 0, IPC_NOWAIT), EINVAL);
    ERROR(msgrcv(q, &out, 1, 0, IPC_NOWAIT), ENOMSG);
cleanup:
    if (ro >= 0 && msgctl(ro, IPC_RMID, NULL)) return 2;
    if (q >= 0 && msgctl(q, IPC_RMID, NULL)) return 3;
    if (!rc) puts("queue: permissions priority truncation faults capacity fork removal");
    return rc;
}
'''


class SysMessage(unittest.TestCase):
    def test_linux_abi(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            binary = Path(tmp) / 'sysmessage'
            subprocess.run(['cc', '-O2', '-x', 'c', '-', '-o', binary],
                           input=PROBE.encode(), check=True, timeout=30)
            native = subprocess.check_output([binary], cwd=tmp, timeout=30)
            self.assertEqual(native, b'queue: permissions priority truncation faults capacity fork removal\n')
            for backend in ('--kvm', '--tcg'):
                with self.subTest(backend=backend):
                    result = subprocess.run([KERNEL, backend, '--report', '--memory', '256',
                                             '--elf', '/sysmessage', binary, '--', '/sysmessage'],
                                            cwd=tmp, stdin=subprocess.DEVNULL,
                                            capture_output=True, timeout=45)
                    self.assertEqual((result.returncode, result.stdout),
                                     (0, b'Form Kernel: x86_64\n' + native +
                                      b'\nForm Kernel: exit 0x0 \n'), result.stderr)

    def test_repinned(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp)
            for module in ('Architecture', 'SysMessage', 'SysMessageFlow', 'SysMessageLaw', 'Frame', 'Words'):
                shutil.copyfile(HERE / (module + '.form'), root / (module + '.form'))
            profile = root / 'Architecture.form'
            pinned = profile.read_bytes()
            frame = root / 'frame'
            body = root / 'SysMessage.form'
            flow = root / 'SysMessageFlow.form'
            source, plan = body.read_text(), flow.read_text()

            def check():
                return subprocess.run([FORM, '--proof-frame', 'SysMessage.form', frame],
                                      cwd=root, capture_output=True, timeout=30)

            # The v2 closure pins space declarations, but the CPS term only carries the base.
            self.assertIn(f'space smPending {256 * 8}', (root / 'SysMessage.form').read_text().splitlines())
            valid = check()
            self.assertEqual(valid.returncode, 0, valid.stderr)
            good = frame.read_bytes()
            self.assertTrue(good)
            for declaration, before, after, old, new in (
                ('ArchFlow_smSnapshot', 'slot >= 2097152', 'slot >= 2097151', None, None),
                ('SmSlot', 'slot = slot << 3', 'slot = slot << 4',
                 'shl (shr (sat t1 slot2) (lit 0xd)) (lit 0x3)',
                 'shl (shr (sat t1 slot2) (lit 0xd)) (lit 0x4)'),
                ('SmSlot', 'slot >= 2097152', 'slot >= 2097153',
                 'lt (sat t1 slot2) (lit 0x200000)', 'lt (sat t1 slot2) (lit 0x200001)'),
                ('ArchFlow_smSnapshot', 'n > 8192', 'n > 8193', None, None),
                ('ArchFlow_smPick_scan', 'bound = kind - 1', 'bound = kind - 0', None, None),
                ('ArchFlow_smGet_scan', 'v == 1536', 'v == 1024', None, None),
                ('ArchFlow_smReceive_copy', 'call smDrop q p size', 'call smDrop q p n', None, None),
                ('ArchFlow_sysMessage_scan', 'store64 q 0', 'store64 q 1', None, None),
                ('ArchFlow_smOut', 'kCopy buf src extent', 'kCopy src buf extent', None, None),
                ('SmChecked', 'userOk buf extent 1', 'userOk buf extent 0',
                 'cuserOk buf (plus n (lit 0x8)) (lit 0x1)', 'cuserOk buf (plus n (lit 0x8)) (lit 0x0)'),
                ('SmAdmitted', 'count >= 16', 'count >= 17',
                 'lt count3 (lit 0x10)', 'lt count3 (lit 0x11)'),
                ('SmAdmitted', 'v = v & 128', 'v = v & 256',
                 'band v0 (lit 0x80)', 'band v0 (lit 0x100)'),
                ('SmAdmitted', 'used > 16384', 'used > 16385',
                 'lt (lit 0x4000) (plus used6 n5)', 'lt (lit 0x4001) (plus used6 n5)'),
            ):
                with self.subTest(mutation=after):
                    profile.write_bytes(pinned)
                    self.assertEqual(source.count(before), 1)
                    body.write_text(source.replace(before, after))
                    if old:
                        self.assertEqual(plan.count(old), 2 if before == 'slot = slot << 3' else 1)
                    flow.write_text(plan.replace(old, new) if old else plan)
                    stale = check()
                    self.assertEqual(stale.returncode, 1)
                    digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                          stale.stderr)
                    self.assertIsNotNone(digest, stale.stderr)
                    self.assertEqual(frame.read_bytes(), good)
                    updated, count = re.subn(rb'(?m)^module SysMessage [0-9a-f]{64}$',
                                             b'module SysMessage ' + digest[1], pinned)
                    self.assertEqual(count, 1)
                    profile.write_bytes(updated)
                    rejected = check()
                    self.assertEqual(rejected.returncode, 1, rejected.stderr)
                    expected = f'declaration {declaration} failed type checking\n'.encode()
                    self.assertEqual(rejected.stderr, expected)
                    self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
