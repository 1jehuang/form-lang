"""Exercise the actual Form gate, without running guest instructions or publishing an image."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

if __package__:
    from . import console_io as io, guest_build
else:
    import console_io as io
    import guest_build


VM = bytes.fromhex(
    'b003e6e9b001e6e931c0e6e989f8e6e9c3'
    '89f8e7e8c3'
    '89f8e6e989d189d0e6e9c1e808e6e9bae9000000fcf36ec3'
    'fab004e6e9b001e6e931c0e6e989f8e6e9400fb6c7ba7e00000039d00f47c2ffc0e7f4'
    'f4ebfd')


def flip(data, pos):
    return data[:pos] + bytes([data[pos] ^ 1]) + data[pos+1:]


class ConsoleBinding(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.d = Path(tmp.name)
        cls.root = guest_build.snapshot(cls.d)
        cls.proof = cls.d / 'checked'
        cls.proof.mkdir()
        # Nonzero outer frame with repeated bytes, not a bootable kernel.
        frame = bytes(range(256)) * 12288
        cls.src = frame[:0x5b0] + VM + frame[0x604:]
        cls.dst = io.bind(cls.root, cls.proof, cls.src)

    def work(self):
        return Path(tempfile.mkdtemp(dir=self.d))

    def test_only_output_instructions(self):
        expected = bytearray(self.src)
        for pos in (0x5b2, 0x5b6, 0x5ba, 0x5be, 0x5c3, 0x5c8, 0x5ce, 0x5d3, 0x5db,
                    0x5e1, 0x5e5, 0x5e9, 0x5ed, 0x5ff):
            op = {0x5c3: 'e7e8', 0x5db: 'f36e', 0x5ff: 'e7f4'}.get(pos, 'e6e9')
            self.assertEqual(expected[pos:pos+2], bytes.fromhex(op))
            expected[pos:pos+2] = b'\x90\x90'
        self.assertIs(type(self.dst), bytes)
        self.assertEqual(self.dst, bytes(expected))
        self.assertEqual(self.src[0x5b0:0x604], VM)
        self.assertEqual(self.dst[0x601:0x604], b'\xf4\xeb\xfd')

    def test_source_and_stop(self):
        for pos, site in ((0x5b0, 'Put'), (0x5c3, 'Burst'), (0x5db, 'Debug'),
                          (0x600, 'Halt'), (0x601, 'Stop'), (0x603, 'Stop')):
            with self.subTest(pos=pos), self.assertRaisesRegex(RuntimeError, 'ciChecked' + site):
                io.bind(self.root, self.work(), flip(self.src, pos))
        with self.assertRaisesRegex(RuntimeError, 'ciCheckedPut'):
            io.bind(self.root, self.work(), self.dst)  # No second binding.

    def test_target_before_publication(self):
        # Substitute an actual proposed device, not a digest or a diagnostic.
        for pos, op, site in ((0x5b2, '6690', 'Put'), (0x5b6, 'e6e9', 'Put'),
                              (0x5c0, '90', 'Put'), (0x5c3, 'e7e8', 'Burst'),
                              (0x5da, 'fd', 'Debug'), (0x5db, 'f36e', 'Debug'),
                              (0x5de, 'fb', 'Halt'), (0x5ff, 'e7f4', 'Halt')):
            bad = bytearray(self.dst[0x5b0:0x601])
            start = pos - 0x5b0
            bad[start:start+len(op)//2] = bytes.fromhex(op)
            with self.subTest(pos=pos), patch.object(io, '_CONSOLE', bytes(bad)):
                with self.assertRaisesRegex(RuntimeError, 'ciChecked' + site):
                    io.bind(self.root, self.work(), self.src)
        # Keep the proposal intact but damage the actual linked bytes.
        with patch.object(io, '_link', return_value=flip(self.dst, 0x5ef)):
            with self.assertRaisesRegex(RuntimeError, 'ciCheckedHalt'):
                io.bind(self.root, self.work(), self.src)

    def test_geometries(self):
        for idx, site in enumerate(('Put', 'Put', 'Burst', 'Debug', 'Halt', 'End')):
            cuts = list(io._CUTS)
            cuts[idx] += 1
            with self.subTest(idx=idx), patch.object(io, '_CUTS', cuts):
                with self.assertRaisesRegex(RuntimeError, 'ciChecked' + site):
                    io.bind(self.root, self.work(), self.src)
        with patch.object(io.efi, 'LOW_BASE', 0x100001), self.assertRaisesRegex(RuntimeError, 'ciCheckedBase'):
            io.bind(self.root, self.work(), self.src)

    def test_frame_and_size(self):
        for pos in (0, 0x5af, 0x601, 0x604, 0x1fffff, len(self.dst)-1):
            with self.subTest(pos=pos), patch.object(io, '_link', return_value=flip(self.dst, pos)):
                with self.assertRaisesRegex(ValueError, 'surrounding image'):
                    io.bind(self.root, self.work(), self.src)
        for src in (self.src[:-1], self.src + b'\0', bytearray(self.src)):
            with self.assertRaisesRegex(ValueError, 'console input'):
                io.bind(self.root, self.work(), src)
        with patch.object(io, '_CONSOLE', io._CONSOLE[:-1]), self.assertRaisesRegex(ValueError, 'surrounding'):
            io.bind(self.root, self.work(), self.src)

    def test_native_surroundings(self):
        # Admit synthetic provider tapes only up to the frame gate. No
        # provider, final supervisor hash or machine proof is inferred here.
        bodies = {'Count': b'C'*96, 'Door': b'D'*249}
        linked = io._install(self.dst, bodies)
        with patch.object(io, '_providers', return_value=({}, bodies)):
            for pos in (0, 0x5b2, 0xacb, 0xb2e, 0x40000, 0x712a8, 0x713c5,
                        0x1f9000, len(linked)-1):
                with self.subTest(pos=pos), patch.object(io, '_install', return_value=flip(linked, pos)):
                    with self.assertRaisesRegex(ValueError, 'native binding changed surrounding image'):
                        io.native(self.root, self.work(), self.d, self.src, b'')
            for bad in (linked[:-1], linked + b'\0', bytearray(linked)):
                with patch.object(io, '_install', return_value=bad):
                    with self.assertRaisesRegex(ValueError, 'native binding changed surrounding image'):
                        io.native(self.root, self.work(), self.d, self.src, b'')

    def test_native_frame_proof(self):
        # Independently challenge all three arbitrary outside tapes and
        # both extents in the proof, not the check on Python byte slices.
        work = shutil.copytree(self.proof, self.work() / 'twin')
        for module in ('ConsoleTwin', 'ConsoleTwinCheck'):
            shutil.copy(Path(io.__file__).with_name(module + '.form'), work)
        bodies = {'Count': b'C'*96, 'Door': b'D'*249}
        pcs = dict(arena=0x1cc000, twinPage=0x2f9000, cpuCount=0x100acc,
                   kMemory=0x100b2e, twinDoor=0x1712a9, fdTransfer=0x1713c5)
        quote = io._native_quote(pcs, bodies, self.dst, io._install(self.dst, bodies))
        (work / 'ConsoleTwinBytes.form').write_bytes(quote)
        path = work / 'ConsoleTwinCheck.form'
        text = path.read_text()
        cmd = (self.root / 'form', '--check', path.name)
        self.assertIn(b'checked cnCheckedFrame by term', guest_build.run(work, *cmd))
        for old, new, claim in (
            ('l qCountDst', 'm qCountDst', 'Frame'),
            ('qCountDst m', 'qCountDst r', 'Frame'),
            ('qDoorDst r', 'qDoorDst l', 'Frame'),
            ('CIExtent qCountSrc', 'CIExtent qDoorSrc', 'CountExtent'),
            ('CIExtent qDoorSrc', 'CIExtent qCountSrc', 'DoorExtent'),
        ):
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, new))
            with self.subTest(change=new), self.assertRaisesRegex(RuntimeError, 'cnChecked' + claim):
                guest_build.run(work, *cmd)

    def test_stale_or_missing_proof(self):
        with self.assertRaisesRegex(ValueError, 'empty private'):
            io.bind(self.root, self.proof, self.src)
        with patch.object(io, '_PROOF', '0' * 64), self.assertRaisesRegex(ValueError, 'unreviewed'):
            io.bind(self.root, self.work(), self.src)

        def intercept(d, *cmd):
            log = guest_build.run(d, *cmd)
            if '--check' in cmd:
                if remove:
                    return log.replace(b'checked ciCheckedFrame by term', b'')
                (d / 'ConsoleIoBytes.form').write_bytes(b'')
            return log

        for remove, error in ((True, 'missing console proof'), (False, 'evidence changed')):
            with patch.object(io.efi, 'run', intercept), self.assertRaisesRegex(ValueError, error):
                io.bind(self.root, self.work(), self.src)

    def test_proof_depends_on_import_abi_and_frame(self):
        # Change private proof copies directly so that the admission pin
        # does not mask type-checking failures in the proof itself.
        for module, old, new, claim in (
            ('EntryImage', 'x5 b89 bf8 be7 be8 bc3', 'x5 b89 bf8 b90 b90 bc3', 'ciBurstOK'),
            ('ConsoleIo', 'ret g s (byte be9)', 'ret g s (byte b00)', 'ciDebugOK'),
            ('ConsoleIoCheck', 'qHaltDst qStopDst', 'qHaltDst qHaltDst', 'ciCheckedLoop'),
            ('ConsoleIoCheck', 'qDebugDst qHaltDst', 'qDebugDst qBurstDst', 'ciCheckedExtent'),
            ('ConsoleIoCheck', 'qDebugDst qHaltDst', 'qDebugDst qHaltSrc', 'ciCheckedFrame'),
        ):
            work = shutil.copytree(self.proof, self.work() / 'bad')
            path = work / (module + '.form')
            text = path.read_text()
            self.assertEqual(text.count(old), 1)
            path.write_text(text.replace(old, new))
            with self.subTest(claim=claim), self.assertRaisesRegex(RuntimeError, claim):
                guest_build.run(work, self.root / 'form', '--check', 'ConsoleIoCheck.form')


if __name__ == '__main__':
    unittest.main()
