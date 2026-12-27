"""Host-only snapshots against strict PeerReturn assembly."""
import ctypes as ct
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest

from host_fixture import architecture, stage_host

HERE = Path(__file__).resolve().parent
FORM = HERE.parents[1] / 'form'
GPA = 0x380000
LIMIT = 1 << 47
# OUT address, vector, hardware error word, action
EXITS = ((0x1005B2, 0, False, 2), (0x1005B6, 1, False, 2),
         (0x1005BA, 3, False, 2), (0x1005BE, 6, False, 2),
         (0x1005C8, 14, True, 2), (0x1005CE, 17, True, 2),
         (0x1005D3, 32, False, 0), (0x1005E1, 13, True, 2),
         (0x1005E5, 13, False, 2), (0x1005C3, 256, False, 1))


class PeerReturn(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.cwd = Path(temp.name).resolve()
        self.profile = stage_host(self.cwd)

    def compile(self, mode='--proof-frame', output='frame'):
        pin = architecture(self.profile)
        return subprocess.run([FORM, mode, '--architecture', pin, 'PeerReturn.form', output],
                              cwd=self.cwd, capture_output=True, timeout=120)

    def test_exits(self):
        result = self.compile('--assembly', 'peer.s')
        self.assertEqual(result.returncode, 0, result.stderr)
        subprocess.run(['cc', '-shared', '-nostdlib', '-Wl,-z,noexecstack', 'peer.s', '-o', 'peer.so'],
                       env=dict(os.environ, TMPDIR=str(self.cwd)), check=True, cwd=self.cwd)
        peer = ct.CDLL(str(self.cwd / 'peer.so')).fk_4_peerReturn
        peer.argtypes = [ct.c_void_p, ct.c_uint64, ct.c_void_p, ct.c_void_p]
        peer.restype = ct.c_uint64
        for out, vector, coded, action in EXITS:
            buf = (ct.c_uint64 * 1024)(*range(1024))
            regs = (ct.c_uint64 * 18)(*(0xABCD000000000000 + i for i in range(18)))
            special = (ct.c_uint64 * 39)()
            special[1] = 8 << 32
            special[9], special[12], special[29] = LIMIT - 1, 0x888, 0xDEADBEEF12345678
            regs[16] = out + 2
            ip, flags, sp = 0x401234, 0x246, LIMIT - 8
            buf[-6:] = [0x123, ip, 35, flags, sp, 27]
            changes = [(regs, 16, out), (special, 1, 35 << 32), (special, 2, 3),
                       (special, 9, LIMIT), (special, 12, 2**64 - 1)]
            if action == 1:
                regs[2], regs[11], regs[6] = ip, flags, sp
                buf[-6:] = [0] * 6
                changes += [(regs, 6, LIMIT), (regs, 2, LIMIT)]
            else:
                regs[6] = GPA + 8192 - (48 if coded else 40)
                changes += [(buf, -4, 8), (buf, -1, 16), (buf, -5, LIMIT), (buf, -2, LIMIT),
                            (regs, 6, GPA + 8192 - (40 if coded else 48)), (regs, 6, 1),
                            (regs, 6, GPA + 16384 - (48 if coded else 40))]
            for target, slot, value in changes:
                with self.subTest(out=out, slot=slot, value=value):
                    old = target[slot]
                    target[slot] = value
                    before = bytes(buf)
                    self.assertEqual(peer(buf, GPA, regs, special), 0)
                    self.assertEqual(bytes(buf), before)
                    target[slot] = old
            with self.subTest(out=out):
                expected = type(buf).from_buffer_copy(buf)
                expected[2:4] = [action, special[29]]
                expected[10:12] = [special[9], special[12]]
                expected[32:47] = [regs[i] for i in (15, 14, 13, 12, 11, 10, 9, 8, 7, 5, 4, 3, 2, 1, 0)]
                expected[47:54] = [vector, 0x123 if coded else 0, ip, 35, flags, sp, 27]
                before = bytes(regs), bytes(special)
                self.assertEqual(peer(buf, GPA, regs, special), 1)
                self.assertEqual(bytes(buf), bytes(expected))
                self.assertEqual((bytes(regs), bytes(special)), before)

    def test_repinned_rejection(self):
        valid = self.compile()
        self.assertEqual(valid.returncode, 0, valid.stderr)
        frame = self.cwd / 'frame'
        good = frame.read_bytes()
        self.assertTrue(good)
        profile = self.profile.read_bytes()
        source = self.cwd / 'PeerReturn.form'
        flow = self.cwd / 'PeerReturnFlow.form'
        code, plan = source.read_text(), flow.read_text()
        for old, new, decl, both in (
                ('load64 regs 0\n', 'load64 regs 8\n', 'ArchFlow_peerReturn_save', None),
                ('0x1005d5', '0x1005d6', 'ArchFlow_peerReturn', None),
                ('load64 buf 8144', 'load64 sp 8144', 'ArchFlow_peerReturn_trap', None),
                ('load64 buf 8144', 'load64 sp 8144', 'PeerStackChecked',
                 ('read64 buf (lit 0x1fd0)', 'read64 sp (lit 0x1fd0)')),
                ('gpa + 8192', 'gpa + 16384', 'PeerStackChecked',
                 ('plus gpa (lit 0x2000)', 'plus gpa (lit 0x4000)')),
                ('vec = 32', 'vec = 33', 'PeerDispatchChecked',
                 ('enter (lit 0x20)', 'enter (lit 0x21)'))):
            with self.subTest(decl=decl):
                self.assertEqual(code.count(old), 1)
                source.write_text(code.replace(old, new))
                flow.write_text(plan.replace(*both) if both else plan)
                self.profile.write_bytes(profile)
                stale = self.compile()
                self.assertEqual(stale.returncode, 1)
                digest = re.fullmatch(rb'architecture source closure differs; computed SHA256: ([0-9a-f]{64})\n',
                                      stale.stderr)
                self.assertIsNotNone(digest, stale.stderr)
                self.assertEqual(frame.read_bytes(), good)
                updated, count = re.subn(rb'(?m)^module PeerReturn [0-9a-f]{64}$',
                                         b'module PeerReturn ' + digest[1], profile)
                self.assertEqual(count, 1)
                self.profile.write_bytes(updated)
                rejected = self.compile()
                self.assertEqual(rejected.returncode, 1)
                self.assertEqual(rejected.stderr, f'declaration {decl} failed type checking\n'.encode())
                self.assertEqual(frame.read_bytes(), good)


if __name__ == '__main__':
    unittest.main()
