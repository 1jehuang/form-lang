"""Recheck the whole loaded program without executing any mutated image."""
from pathlib import Path
import os
import struct
import subprocess
import tempfile
import unittest

import linked


class SupervisorLink(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.image = linked.IMAGE.read_bytes()
        cls.program = linked.check(cls.image)

    def host_pin(self, data):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            path = Path(d) / 'kernel.elf'
            path.write_bytes(data)
            return subprocess.run(['bash', linked.HERE/'check-link.sh', path],
                                  capture_output=True, timeout=10).returncode

    def test_inventory(self):
        p = self.program
        self.assertEqual((len(linked.RAW), len(p.starts), len(p.calls), len(p.text)),
                         (25, 1024, 3510, 435988))
        self.assertTrue({'kBegin', 'kFinish', 'imageUid', 'taskHandoff', 'fdInputCount',
                         'cpuCount', 'taskBound', 'stampSet', 'pinRoom', 'pinSpan', 'ptyOpen', 'bootCommand',
                         'fbAdmit', 'fbInfo', 'fbIO', 'fdIO', 'fdTransfer', 'bvOperation',
                         'vtStart', 'vtInfo', 'vtIO', 'vdStart', 'vdCommit', 'vdWait',
                         'bvCell', 'bvAttach', 'bvUmount', 'bvChange',
                         'keyPump', 'keyEvent', 'keyFrame', 'keyDecode', 'keyReady', 'keyInfo', 'keyIO'} <= p.starts.keys() - linked.RAW.keys())
        # Scalar and vector paths must not add a call frame to ordinary I/O.
        start = p.starts['fdIO']
        end = min(pc for pc in p.starts.values() if pc > start)
        direct = [callee for pc, callee, _ in p.calls if start <= pc < end]
        self.assertEqual(direct.count('vtIO'), 2)
        self.assertEqual(direct.count('keyIO'), 2)
        self.assertEqual(direct.count('fbIO'), 2)
        self.assertEqual(direct.count('fdTransfer'), 2)
        self.assertEqual(sorted(p.bounds.values()), [5, 19, 20, 24, 32, 43])
        self.assertEqual(len({d for d, _, _, _ in p.print_sites}), 10)
        shared = p.sites['kernelStart', 96]
        self.assertEqual(sorted(value for _, use, _, value in p.print_sites if use == shared),
                         [b'Form Kernel: executable refused'] * 2 +
                         [b'Form Kernel: invalid boot data'] * 2 + [b'Form Kernel: stack unavailable'])
        self.assertEqual((linked.HERE/'linked.sha256').read_text(), p.digest + '  -\n')
        self.assertEqual(self.host_pin(self.image), 0)

    def test_keyboard_ports(self):
        p = self.program
        offsets = []
        for name, port in [('kbdStatus', 0x64), ('kbdData', 0x60)]:
            offset = p.starts[name]
            self.assertEqual(p.text[offset:offset + 8], bytes([0xb8, 0, 0, 0, 0, 0xe4, port, 0xc3]))
            self.assertEqual(sum(target == name for _, target, _ in p.calls), 1)
            offsets.append(4096 + offset + 6)
        # Same ABI, ports and lengths; only the two authorities are exchanged.
        status, data = offsets
        wrong = bytearray(self.image)
        wrong[status], wrong[data] = wrong[data], wrong[status]
        with self.assertRaisesRegex(ValueError, 'unreviewed raw entry bytes'):
            linked.check(bytes(wrong))
        self.assertNotEqual(self.host_pin(wrong), 0)

    def test_translation_faults(self):
        p = self.program
        # Mutate opcodes, frame and operands, both branch widths, a signed
        # relocation, implicit return and the two data classes independently.
        def site(name, index):
            return 4096 + p.sites[name, index]

        call = next(s for s, target, _ in p.calls if target == 'kPrefix')
        near = next(s for s in p.sites.values() if p.text.startswith(b'\xe9', s))
        ro = struct.unpack_from('<I', self.image, 52 + 2*32 + 4)[0]
        rw = struct.unpack_from('<I', self.image, 52 + 3*32 + 4)[0]
        for label, pos in [
            ('raw body', 4096 + p.starts['kCopy'] + 3),
            ('frame size', 4096 + p.starts['kZero'] + 7),
            ('local', site('kZero', 0) + 3),
            ('load width', site('kPuts', 1) + 6),
            ('conditional branch', site('kPuts', 2) + 14),
            ('short target', site('kPuts', 5) + 1),
            ('near target', 4096 + near + 1),
            ('call displacement', 4096 + call + 1),
            ('word shift', site('pgFresh', 0) + 7),
            ('literal pointer', site('kernelStart', 0) + 3),
            ('literal terminator', ro + len(b'Form Kernel: x86_64')),
            ('boot data', rw + 32),
            ('zero-fill length', 52 + 3*32 + 20),
            ('final return', 4096 + len(p.text) - 1),
        ]:
            with self.subTest(label=label):
                altered = bytearray(self.image)
                altered[pos] ^= 1
                with self.assertRaises(ValueError):
                    linked.check(altered)
                self.assertNotEqual(self.host_pin(altered), 0)

    def test_print_join(self):
        procs, literals, _ = linked.inventory(linked.HERE)
        # One path to the shared refusal label now passes a writable buffer.
        # At other reaching definitions msg is still an immutable literal.
        body = procs['kernelStart'].body
        body[body.index('msg = addr badStack')] = 'msg = addr arena'
        with self.assertRaisesRegex(ValueError, 'read-only literal'):
            linked.literal_calls(procs, literals)

    def test_short_read(self):
        # No accepting a truncated final MOV or a missing load segment.
        truncated = self.image[:4096 + len(self.program.text) - 1]
        with self.assertRaises(ValueError):
            linked.check(truncated)
        self.assertNotEqual(self.host_pin(truncated), 0)


if __name__ == '__main__':
    unittest.main()
