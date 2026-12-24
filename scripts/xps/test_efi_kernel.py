"""Local mutation checks. No guest or privileged loader bytes executed here."""
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
from struct import pack
import subprocess
import tempfile
import unittest

if __package__:
    from . import efi_guest, efi_kernel as efi, guest_build
else:
    import efi_guest
    import efi_kernel as efi
    import guest_build


def closure(d, name):
    # Only for a negative test. Reach the independent flow checker rather
    # than letting the source-closure digest reject a changed procedure.
    h = sha256()
    queue = [name]
    seen = set()
    for key in queue:
        if key in seen:
            continue
        seen.add(key)
        data = (d / (key + '.form')).read_bytes()
        h.update(key.encode() + b'\0' + data + b'\0')
        queue.extend(re.findall(r'^import (\w+)$', data.decode(), re.M))
    return h.hexdigest()


class Loader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.root = guest_build.snapshot(cls.work)
        cls.k = cls.root / 'scripts/kernel'
        cls.loader = efi.loader(cls.root, cls.work)

    def test_work(self):
        parts = [(self.work / 'checked' / (module + '.s')).read_bytes() for module in efi.MODULES]
        report = (self.work / 'boot.work').read_bytes()
        efi._work('EfiProfile', parts, report)
        for old, new in [(b'ops=xQz', b'ops=xRz'), (b'CESpep', b'pESpep'),
                         (b'SwiiiASt', b'SriiiASt'),
                         (b'branch=16', b'branch=15'), (b'Vi3t', b'ViIt'), (b'i5tK', b'iUtK')]:
            with self.subTest(old=old):
                self.assertIn(old, report)
                with self.assertRaisesRegex(ValueError, 'wrong boot'):
                    efi._work('EfiProfile', parts, report.replace(old, new, 1))
        for stale in [parts[:1], parts[:-1], parts[::-1], [*parts[:-1], parts[-1] + b'\n']]:
            with self.assertRaisesRegex(ValueError, 'wrong boot'):
                efi._work('EfiProfile', stale, report)
        with self.assertRaisesRegex(ValueError, 'wrong boot'):
            efi._work('BootContract', parts, report)
        efi._work('EfiProfile', parts, report)

    def test_pe(self):
        # Decoy data for link tests only. Never put this on a guest drive.
        app = efi.application(self.work, self.loader, bytes(1 << 20), b'X' * 512)
        payload = (self.work / 'payload.bin').read_bytes()
        text, _ = self.loader
        self.assertEqual(payload, pack('<QQ', 512, 0x100058) + bytes(1 << 20) +
                         sha256(b'X' * 512).digest() + bytes(40))
        marker = b'\x28\xb5\x2f\xfd'
        for carrier, plain in ((marker, b''), (marker, None), (b'raw', b'plain')):
            with self.assertRaises(ValueError):
                efi.application(self.work, self.loader, bytes(1 << 20), carrier, expanded=plain)
        self.assertNotIn(b'X' * 512, app)
        for pos in (0, 128, 160, 212, 296, 384, 424, 460, 512, 1024, 1400,
                    efi.DATA_FILE, efi.DATA_FILE + 8, efi.DATA_FILE + 7 + len(payload), -512, -504, -1):
            with self.subTest(pos=pos):
                bad = bytearray(app)
                bad[pos] ^= 1
                with self.assertRaises(ValueError):
                    efi.check_pe(bad, text, payload)
        with self.assertRaises(ValueError):
            efi.check_pe(app, text, payload[:-1])
        with self.assertRaises(ValueError):
            efi.application(self.work, self.loader, bytes(1 << 20), b'')

    def test_twin(self):
        elf = bytearray((self.work / 'boot.elf').read_bytes())
        # Alter the actual Multiboot destination without changing code size.
        pos = elf.index(bytes.fromhex('ba 0c 00 10 00 ff e2'), 4096, 4096 + efi.RAW_SIZE)
        elf[pos+1] ^= 4
        with self.assertRaisesRegex(ValueError, 'unreviewed EFI ABI'):
            efi._text(elf)
        # The machine check, not just PE equality, must catch bad lowering.
        elf[pos+1] ^= 4
        elf[4096+efi.RAW_SIZE] ^= 1
        (self.work / 'bad.elf').write_bytes(elf)
        with self.assertRaisesRegex(RuntimeError, 'machine'):
            guest_build.run(self.work, 'bash', 'q/machine/check.sh', self.root / 'form',
                            'linux', self.work / 'bad.elf', ','.join(efi.MODULES))

    def test_missing_evidence(self):
        path = self.k / 'machine/QuoteSource.awk'
        saved = path.read_bytes()
        try:
            path.unlink()
            with self.assertRaisesRegex(ValueError, 'machine evidence'):
                efi._inputs(self.root)
        finally:
            path.write_bytes(saved)

    def test_admission(self):
        # A new digest is not a proof of the changed semantics. Each test
        # reaches the specified independent procedure or cut obligation.
        cases = [
            ('EfiLoad', 'efiSnapshot', 'if stride < 40', 'if stride < 32'),
            ('EfiLoad', 'efiEnd', 'key = load64 work EfiWork_key', 'key = load64 work EfiWork_bytes'),
            ('EfiLoad', 'efiEnd', 'if status != 0 goto stop', 'if status != 0 goto enter'),
            ('EfiLoad', 'efiEnd', 'if status == 0 goto admit', 'if status != 0 goto admit'),
            ('EfiLoad', 'efiLoad', 'if base > 0xb4000000', 'if base > 0xb4001000'),
            ('EfiLoad', 'efiStage', 'module = base + 0x111000', 'module = base + 0x11000'),
            ('EfiLoad', 'efiSnapshot', 'get size buffer key width version',
             'get size buffer key version width'),
            ('EfiLoad', 'efiLoad', 'store64 base status 200', 'store64 base 0 200'),
            ('EfiRamdisk', 'efiRamdisk', '0x5568e42700140304', '0x5568e42700140303'),
            ('EfiRamdisk', 'efiRamdisk', '0x800000000000000e', '0x8000000000000003'),
            ('EfiRamdisk', 'efiRamdisk', 'if path != x', 'if path == x'),
            ('EfiRamdisk', 'efiRamdisk', 'iface path 0 n dst', 'iface path 1 n dst'),
            ('EfiRamdisk', 'efiRamdisk', 'if x != len goto bad', 'if x > len goto bad'),
            ('RootBoot', 'rootLoad', 'if source == 1 goto verify', 'if source == 2 goto verify'),
            ('RootBoot', 'rootLoad', 'if source != 0 goto protocol', 'if source == 0 goto protocol'),
            ('NvQueue', 'nvEncode', 'store32 p 2 0', 'store32 p 1 0'),
            ('NvQueue', 'nvEncode', 'store32 p 7 48', 'store32 p 8 48'),
            ('NvQueue', 'nvWait_poll', 'call efiFail 73', 'call efiFail 74'),
            ('NvQueue', 'nvWait_poll', 'call efiFail 74', 'call efiFail 73'),
            ('NvQueue', 'nvWait_poll', 'if v != phase', 'if v == phase'),
            ('NvQueue', 'nvSubmit_start', 'phase = phase ^ 1', 'phase = phase ^ 0'),
            ('NvController', 'nvBar', '0x00101b36', '0x00111b36'),
            ('NvController', 'nvSize', 'if n != 9', 'if n != 12'),
            ('NvQueue', 'nvEncode', 'store32 p 127 48', 'store32 p 128 48'),
            ('NvQueue', 'nvEncode', 'ptr = q + 0x40000', 'ptr = q + 0x30000'),
            ('NvController', 'nvSetup', 'if x < 4 goto bad', 'if x < 3 goto bad'),
            ('NvController', 'nvList', 'page = ctx + 0xbf000', 'page = ctx + 0xc0000'),
            ('NvController', 'diskWindow', 'room < bytes', 'room < 512'),
            ('NvController', 'diskWindow', 'bytes != 65536', 'bytes != 61440'),
            ('BtMap', 'btRead', 'if limit < size', 'if limit > size'),
            ('BtFile', 'bfBlocks_sector', 'if x > n goto bad', 'if x < n goto bad'),
            ('RootGpt', 'gptSelect_scan', 'if root != 0', 'if root == 0'),
            ('RootGpt', 'rootPart', 'call gptTables h k a b', 'call gptTables h k a a'),
            ('BtMap', 'btLeaf', 'left = count - 2', 'left = count - 3'),
            ('BtMap', 'btLookup_scan', 'tag != kind', 'tag == kind'),
            ('BtMap', 'btChecksum', 'actual != expected', 'actual == expected'),
            ('BtFile', 'bfExtent', 'if x != off', 'if x == off'),
            ('RootDigest', 'rootMatch_compare', 'if x != y goto bad', 'if x == y goto bad'),
            ('RootBoot', 'rootLoad', 'if size != n', 'if size == n'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto stop', 'if ok == 1 goto stop'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto digest', 'if ok == 1 goto digest'),
            ('EfiLoad', 'efiStage', 'call efiCopy table src 72', 'call efiCopy table src 32'),
            ('RootBoot', 'rootExpand', 'if ok != 1 goto frame', 'if ok == 1 goto frame'),
            ('RootBoot', 'rootExpand', 'if ok != 1 goto mismatch', 'if ok == 1 goto mismatch'),
            ('RootBoot', 'rootExpand', 'store32 base endp 68', 'store32 base module 68'),
            ('ZBits', 'zStart', 'if m == 0 goto bad', 'if m == 1 goto bad'),
            ('ZFse', 'zFseRead', 'if 52 < maxSymbol', 'if 53 < maxSymbol'),
            ('ZTables', 'zSeqTable', 'if kind == 1 goto offset', 'if kind == 2 goto offset'),
            ('ZTree', 'zTree', 'store64 ctx 0 128', 'store64 ctx 1 128'),
            ('ZLiterals', 'zLiterals', 'kind = h & 3', 'kind = h & 1'),
            ('ZEmit', 'zMove', 'if room < n goto bad', 'if room > n goto bad'),
            ('ZSequences', 'zSequences', 'if n == 0 goto empty', 'if n == 1 goto empty'),
            ('ZContent', 'zContent', 'if n < 32 goto short', 'if n < 31 goto short'),
            ('ZFrame', 'zExpected', 'size = size + 256', 'size = size + 255'),
            ('ZFrame', 'zBegin', 'x = flag & 11', 'x = flag & 3'),
            ('ZFrame', 'zCeiling', 'if size > 0x20000', 'if size > 0x20001'),
            ('ZFrame', 'zBlock', 'if limit < q goto bad', 'if limit > q goto bad'),
            ('ZFrame', 'zFinish', 'if x != want goto bad', 'if x == want goto bad'),
            ('ZFrame', 'zFrame_next', 'if bit == 0 goto next', 'if bit == 1 goto next'),
        ]
        for name, claim, old, new in cases:
            with self.subTest(claim=claim, old=old), tempfile.TemporaryDirectory(dir=self.work) as tmp:
                d = Path(tmp)
                for mod in (*efi.MODULES, 'EfiProfile', *efi.DEPS):
                    shutil.copy(self.k / (mod + '.form'), d)
                path = d / (name + '.form')
                pin = closure(d, name)
                self.assertIn(old, path.read_text())
                path.write_text(path.read_text().replace(old, new, 1))
                profile = d / 'EfiProfile.form'
                profile.write_text(profile.read_text().replace(pin, closure(d, name)))
                arg = '2:' + efi.digest(profile.read_bytes()) + ' ' + ' '.join(efi.MODULES)
                res = subprocess.run([self.root / 'form', '--assembly', '--architecture', arg,
                                      path, 'test.s'], cwd=d, capture_output=True, timeout=60)
                self.assertNotEqual(res.returncode, 0)
                self.assertFalse((d / 'test.s').exists())
                self.assertIn(('ArchFlow_' + claim + ' failed').encode(), res.stderr + res.stdout)

    def test_frames(self):
        for result, name in enumerate(efi_guest.ROOT_ERRORS, 65):
            with self.assertRaisesRegex(ValueError, 'Form root rejected: ' + name):
                efi_guest.decode(bytes([result]), 2 * result + 1)
        banner = b'Form Kernel: x86_64\n'
        header = pack('<BH', 3, len(banner)) + banner
        finish = b'\x04\x01\x00\x00'
        wire = header + b'\x01\x04\x00' + finish
        self.assertEqual(efi_guest.decode(wire + finish, 3), (0, finish, b'', banner))
        for bad, status in [(wire, 3), (finish, 3), (header + finish, 5),
                            (wire + finish * 2, 3), (header + b'\x05\x01\x00X', 3),
                            (header + finish[:3], 3), (header + b'\x01\x01\x40', 3)]:
            with self.assertRaises(ValueError):
                efi_guest.decode(bad, status)


if __name__ == '__main__':
    unittest.main()
