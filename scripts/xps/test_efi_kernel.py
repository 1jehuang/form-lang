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
    from . import efi_guest, efi_kernel as efi, guest_build, linux_control
else:
    import efi_guest
    import efi_kernel as efi
    import guest_build
    import linux_control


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
        self.assertEqual(len(efi.MODULES), 40)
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
        app = efi.application(self.work, self.loader, bytes(2 << 20), b'X' * 512)
        payload = (self.work / 'payload.bin').read_bytes()
        text, _ = self.loader
        self.assertEqual(payload, pack('<QQ', 512, 0x200058) + bytes(2 << 20) +
                         sha256(b'X' * 512).digest() + bytes(40))
        marker = b'\x28\xb5\x2f\xfd'
        for carrier, plain in ((marker, b''), (marker, None), (b'raw', b'plain')):
            with self.assertRaises(ValueError):
                efi.application(self.work, self.loader, bytes(2 << 20), carrier, expanded=plain)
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
            efi.application(self.work, self.loader, bytes(2 << 20), b'')

        for size in (1 << 20, (2 << 20) - 1, (2 << 20) + 1):
            with self.subTest(size=size), self.assertRaisesRegex(ValueError, 'payload length'):
                efi.application(self.work, self.loader, bytes(size), b'X')

    def test_compressed_receipt(self):
        expanded = linux_control.newc({'/init': b'fixture'})
        carrier = linux_control.zstd(self.work, expanded)
        flat = bytes(2 << 20)
        efi.application(self.work, self.loader, flat, carrier, expanded=expanded)
        self.assertEqual((self.work / 'payload.bin').read_bytes(),
                         pack('<QQ', len(carrier), 0x200058) + flat + sha256(carrier).digest() +
                         pack('<Q', len(expanded)) + sha256(expanded).digest())

    def test_low_window(self):
        # A tiny file-backed prefix with BSS extending right to the end of
        # the allocation is valid. One more byte must never be truncated.
        def flatten(end):
            data = pack('<3I', 0x1badb002, 3, 0xe4524ffb) + b'RW'
            ranges = ((0x100000, 0, 12, 12, 5), (0x101000, 12, 1, 1, 4),
                      (0x102000, 13, 1, end - 0x102000, 6))
            headers = b''.join(pack('<8I', 1, 180 + offset, base, base, length,
                                    size, flags, 4096)
                               for base, offset, length, size, flags in ranges)
            return efi._flat_image(bytes(84) + headers + data, (0x101000, 0x102000, end))

        flat = flatten(0x300000)
        self.assertEqual(len(flat), 2 << 20)
        self.assertEqual(flat[0x1000:0x2001:0x1000], b'RW')
        self.assertFalse(any(flat[0x2001:]))
        with self.assertRaisesRegex(ValueError, 'reserved window'):
            flatten(0x300001)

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
            ('EfiVideo', 'efiVideoRange', 'p & mask', 'p & 0'),
            ('EfiVideo', 'efiVideoRange', 'stop < p', 'stop < 1'),
            ('EfiVideo', 'efiVideoRange', 'base < stop', 'base < p'),
            ('EfiVideo', 'efiVideo', 'base > 0xb4000000', 'base > 0xb4001000'),
            ('EfiVideo', 'efiVideo', 'base & 4095', 'base & 2047'),
            ('EfiVideo', 'efiVideo', 'base boot 328 7', 'base boot 328 3'),
            ('EfiVideo', 'efiVideo', 'load64 boot 320', 'load64 boot 312'),
            ('EfiVideo', 'efiVideo', 'slot 0 0\nif x != 0', 'slot 0 0\nif x == 0'),
            ('EfiVideo', 'efiVideo', 'base mode 40 7', 'base mode 40 3'),
            ('EfiVideo', 'efiVideo', 'x >= len', 'x > len'),
            ('EfiVideo', 'efiVideo', 'len < 36', 'len < 35'),
            ('EfiVideo', 'efiVideo', 'base info len 3', 'base info len 1'),
            ('EfiVideo', 'efiVideoColor', 'f = load32 info 12', 'f = load32 info 16'),
            ('EfiVideo', 'efiVideoColor', 'if f == 1 goto bgr', 'if f == 1 goto rgb'),
            ('EfiVideo', 'efiVideoColor', 'if f == 0 goto rgb', 'if f == 0 goto bgr'),
            ('EfiVideo', 'efiVideoColor', 'if f != 2 goto bad', 'if f != 3 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'x = load32 info 20', 'x = load32 info 24'),
            ('EfiVideo', 'efiVideoColor', 'if x != 0xff00 goto bad', 'if x != 0xff01 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'x = load32 info 28', 'x = load32 info 20'),
            ('EfiVideo', 'efiVideoColor', 'if x != 0xff000000 goto bad', 'if x != 0xfe000000 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'r = load32 info 16', 'r = load32 info 24'),
            ('EfiVideo', 'efiVideoColor', 'b = load32 info 24', 'b = load32 info 16'),
            ('EfiVideo', 'efiVideoColor', 'if r == 0xff goto low', 'if r == 0xfe goto low'),
            ('EfiVideo', 'efiVideoColor', 'if r != 0xff0000 goto bad', 'if r != 0xff0001 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'if b != 0xff goto bad', 'if b != 0xfe goto bad'),
            ('EfiVideo', 'efiVideoColor', 'if b != 0xff0000 goto bad', 'if b != 0xff0001 goto bad'),
            ('EfiVideo', 'efiVideoColor', 'return 0x0810080808000120', 'return 0x0800080808100120'),
            ('EfiVideo', 'efiVideo', 'bar = load64 mode 24', 'bar = load32 mode 24'),
            ('EfiVideo', 'efiVideo', 'if bar < 0x80000000 goto bad', 'if bar < 0x7ffff000 goto bad'),
            ('EfiVideo', 'efiVideo', 'if bar >= 0x1000000000 goto bad', 'if bar > 0x1000000000 goto bad'),
            ('EfiVideo', 'efiVideo', 'x = bar & 4095', 'x = bar & 2047'),
            ('EfiVideo', 'efiVideo', 'x = bar & 4095\nif x != 0 goto bad', 'x = bar & 4095\nif x == 0 goto bad'),
            ('EfiVideo', 'efiVideo', 'x = base + 0xc000000', 'x = base + 0xbfff000'),
            ('EfiVideo', 'efiVideo', 'if bar < x goto bad', 'if bar <= x goto bad'),
            ('EfiVideo', 'efiVideo', 'size = load64 mode 32', 'size = load64 mode 24'),
            ('EfiVideo', 'efiVideo', 'if size > 0x4000000 goto bad', 'if size > 0x4000001 goto bad'),
            ('EfiVideo', 'efiVideo', 'x = load32 info\nif x != 0 goto bad', 'x = load32 info\nif x == 0 goto bad'),
            ('EfiVideo', 'efiVideo', 'color = call efiVideoColor info', 'color = call efiVideoColor mode'),
            ('EfiVideo', 'efiVideo', 'if color == 0 goto bad', 'if color != 0 goto bad'),
            ('EfiVideo', 'efiVideo', 'stride = load32 info 32', 'stride = load32 info 4'),
            ('EfiVideo', 'efiVideo', 'bytes = pitch * height', 'bytes = pitch * width'),
            ('EfiVideo', 'efiVideo', 'stop = bar + bytes', 'stop = bar + pitch'),
            ('EfiVideo', 'efiVideo', 'if bar >= 0x100000000 goto high', 'if bar > 0x100000000 goto high'),
            ('EfiVideo', 'efiVideo', 'if bar >= 0xc0000000 goto middle', 'if bar > 0xc0000000 goto middle'),
            ('EfiVideo', 'efiVideo', 'if stop > 0xc0000000 goto bad', 'if stop > 0xc0001000 goto bad'),
            ('EfiVideo', 'efiVideo', 'if stop > 0xe0000000 goto bad', 'if stop > 0xe0001000 goto bad'),
            ('EfiVideo', 'efiVideo', 'if stop > 0x1000000000 goto bad', 'if stop > 0x1000001000 goto bad'),
            ('EfiVideo', 'efiVideo', 'store64 base bar 88', 'store32 base bar 88'),
            ('EfiVideo', 'efiVideo', 'store32 base pitch 96', 'store32 base width 96'),
            ('EfiVideo', 'efiVideo', 'store32 base width 100', 'store32 base height 100'),
            ('EfiVideo', 'efiVideo', 'store32 base height 104', 'store32 base width 104'),
            ('EfiVideo', 'efiVideo', 'store64 base color 108', 'store64 base color 112'),
            ('EfiVideo', 'efiVideo', 'store64 base 0x3150474b464d5246 120', 'store64 base 0x3150474b464d5247 120'),
            ('EfiVideo', 'efiVideo', 'width < 640', 'width < 639'),
            ('EfiVideo', 'efiVideo', 'width > 4096', 'width > 4095'),
            ('EfiVideo', 'efiVideo', 'height < 480', 'height < 479'),
            ('EfiVideo', 'efiVideo', 'height > 2160', 'height > 2161'),
            ('EfiVideo', 'efiVideo', 'stride < width', 'stride < height'),
            ('EfiVideo', 'efiVideo', 'stride > 4096', 'stride > 4097'),
            ('EfiVideo', 'efiVideo', 'stride * 4', 'stride * 3'),
            ('EfiVideo', 'efiVideo', 'size < bytes', 'size < pitch'),
            ('EfiVideo', 'efiVideoColor', '0x0800080808100120', '0x0810080808000120'),
            ('EfiVideo', 'efiVideo', 'store32 base 4109', 'store32 base 13'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base',
             'if status != 0 goto noVideo\ncall efiVideo boot base\nnoVideo:'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base',
             'call efiVideo boot base\ncall efiVideo boot base'),
            ('EfiLoad', 'efiLoad', 'call efiVideo boot base\ncall efiEnd handle work base get leave',
             'call efiEnd handle work base get leave\ncall efiVideo boot base'),
            ('EfiLoad', 'efiEnd', 'if ok == 0 goto before',
             'if ok == 0 goto before\ncall efiInvoke get 0 0 0 0 0'),
            ('EfiLoad', 'efiEnd', 'if ok == 0 goto stop',
             'if ok == 0 goto stop\ncall efiInvoke get 0 0 0 0 0'),
            ('EfiLoad', 'efiLoad', 'dtProbe boot base len status', 'dtProbe boot base len 0'),
            ('DiskBoot', 'dtProbe', 'if ramdisk != 0 goto protocol', 'if ramdisk != 2 goto protocol'),
            ('DiskKey', 'dtTag', 'if n != 50 goto skip0', 'if n != 49 goto skip0'),
            ('FwDisk', 'fwRead', 'if id != x goto bad', 'if id == x goto bad'),
            ('FwDisk', 'fwRead', 'if lba > x goto bad', 'if lba >= x goto bad'),
            ('FwDisk', 'fwRead', 'id = bytes >> 9', 'id = bytes >> 10'),
            ('FwDisk', 'fwRead', 'if fn != id goto bad', 'if fn == id goto bad'),
            ('FwDisk', 'fwIdentify_scan', 'store64 ctx x 16', 'store64 ctx x 8'),
            ('FwDisk', 'fwMatch', '0x7ffffffffffff', '0x8000000000000'),
            ('RootGpt', 'gptSelect_scan', '0xe47d47d8693d798e', '0xe47d47d8693d798f'),
            ('RootGpt', 'gptSelect_scan', 'if key == 0 goto next', 'if key != 0 goto next'),
            ('RootGpt', 'gptSelect_scan', 'call gptEqual u key 16', 'call gptEqual u key 8'),
            ('RootGpt', 'rootPart', 'call gptSelect a limit key', 'call gptSelect a limit 0'),
            ('DiskBoot', 'dtProbe', 'guid = base + 512\nif key == 3 goto filesystem',
             'guid = base + 520\nif key == 3 goto filesystem'),
            ('DiskBoot', 'dtBind', 'guid = base + 512', 'guid = base + 520'),
            ('RootBoot', 'rootLoad', 'call rootPart ctx 0', 'call rootPart ctx ctx'),
            ('DiskBoot', 'dtBind', 'y = load64 base 520', 'y = load64 base 512'),
            ('DiskKey', 'dtUuid_loop', 'q = dst + i', 'q = dst + 0'),
            ('DiskKey', 'dtApply', 'if tag != 33 goto gpt', 'if tag == 33 goto gpt'),
            ('RootGpt', 'gptSelect_scan', 'if key == 1 goto select', 'if key != 1 goto select'),
            ('DiskBoot', 'dtProbe', 'if key == 3 goto filesystem', 'if key != 3 goto filesystem'),
            ('DiskBoot', 'dtProbe', 'call rootPart ctx 1', 'call rootPart ctx guid'),
            ('DiskBoot', 'dtProbe', 'disk = ctx + 80', 'disk = ctx + 88'),
            ('DiskBoot', 'dtProbe', 'call btUuid guid disk', 'call btUuid guid guid'),
            ('DiskBoot', 'dtProbe', 'if ok != 1 goto mismatch', 'if ok == 1 goto mismatch'),
            ('DiskBoot', 'dtProbe', 'return 86', 'return 80'),
            ('DiskRoster', 'dtSibling_scan', 'if x == id goto found', 'if x != id goto found'),
            ('DiskRoster', 'dtNamed_scan', 'if x != len goto next', 'if x == len goto next'),
            ('DiskRoster', 'dtSlot_scan', 'if x == seq goto bad', 'if x != seq goto bad'),
            ('DiskRoster', 'dtAdd', 'store64 h x 40', 'store64 h x 48'),
            ('DiskRoster', 'dtAnchor', 'if off != 5 goto bad', 'if off == 5 goto bad'),
            ('DiskTop', 'dtTopFree_scan', 'if x == off goto bad', 'if x != off goto bad'),
            ('DiskTop', 'dtTopMatch', 'if x != 23 goto bad', 'if x == 23 goto bad'),
            ('DiskTop', 'dtTopEntry', 'if gen < x goto bad', 'if gen > x goto bad'),
            ('DiskTop', 'dtTop', 'store64 h 3 96', 'store64 h 1 96'),
            ('DiskTree', 'dtRootMeta', 'if gen != x goto bad', 'if gen == x goto bad'),
            ('DiskTree', 'dtRootMeta', 'store64 h gen 72', 'store64 h addr 72'),
            ('DiskTree', 'dtReady', 'if left == 0 goto bad', 'if left != 0 goto bad'),
            ('DiskTree', 'dtReady_scan', 'if x != expected goto bad', 'if x == expected goto bad'),
            ('DiskTree', 'dtEntry', 'if owner == 5 goto top', 'if owner != 5 goto top'),
            ('DiskTree', 'dtEntry', 'if owner != selected goto bad', 'if owner == selected goto bad'),
            ('DiskTree', 'dtLocate', 'call dtReady h 3', 'call dtReady h 1'),
            ('DiskTree', 'dtLocate', 'call dtReady h 19', 'call dtReady h 3'),
            ('DiskTree', 'dtLocate', 'selected = load64 h 48', 'selected = load64 h 40'),
            ('DiskTree', 'dtLocate', 'if x == 0 goto bad\nstore64 s selected 120', 'if x != 0 goto bad\nstore64 s selected 120'),
            ('DiskTree', 'dtLocate', 'call bfWalk ctx 5 addr gen level', 'call bfWalk ctx 1 addr gen level'),
            ('DiskTree', 'dtLocate', 'gen = load64 h 72', 'gen = load64 h 64'),
            ('DiskTree', 'dtLocate', 'x = load64 h 96\nif x != 3', 'x = load64 h 96\nif x == 3'),
            ('DiskTree', 'dtLocate', 'call dtReady h 31', 'call dtReady h 19'),
            ('DiskTree', 'dtTree', 'call dtLocate ctx s h', 'call dtLocate ctx s s'),
            ('DiskRoster', 'dtBack', 'if x != seq goto bad', 'if x == seq goto bad'),
            ('DiskNode', 'dtNode', 'if id <= x goto bad', 'if id < x goto bad'),
            ('DiskNode', 'dtNode', 'if size > 4095 goto bad', 'if size > 4096 goto bad'),
            ('DiskNode', 'dtLink', 'expected = stored + 21', 'expected = stored + 20'),
            ('DiskNode', 'dtLink', 'efiCopy dst src size', 'efiCopy dst src stored'),
            ('DiskNode', 'dtText_loop', 'tail:\nif x != 0 goto bad', 'tail:\nif x == 0 goto bad'),
            ('DiskNames', 'dtType', 'if tag != 7 goto bad', 'if tag != 1 goto bad'),
            ('DiskOrder', 'dtoValid', 'if m != 0xa1ff goto bad', 'if m == 0xa1ff goto bad'),
            ('DiskPack', 'dtMode', 'if mode != 0x81ed goto bad', 'if mode == 0x81ed goto bad'),
            ('DiskNames', 'dtRef', 'if idx < 2 goto bad', 'if idx < 1 goto bad'),
            ('DiskNames', 'dtPeer', 'dtEqual src dst len', 'dtEqual src src len'),
            ('DiskNode', 'dtReserve', 'store64 row 0 56', 'store64 row 1 56'),
            ('DiskNames', 'dtFind', 'base = h + 0x20000', 'base = h + 8192'),
            ('DiskNames', 'dtFind_scan', 'lo = mid + 1', 'lo = mid + 0'),
            ('DiskNode', 'dtReserve', 'if count >= 4096 goto bad', 'if count > 4096 goto bad'),
            ('DiskNames', 'dtFind', 'if 4096 < count goto bad', 'if 4097 < count goto bad'),
            ('DiskNames', 'dtFind_scan', 'row = mid << 13', 'row = mid << 12'),
            ('DiskOrder', 'dtoMerge_loop', 'if cmp == 0 goto bad', 'if cmp == 2 goto bad'),
            ('DiskOrder', 'dtoCompare_loop', 'if x < y goto before', 'if x > y goto before'),
            ('DiskOrder', 'dtOrder', 'if count > 4096 goto bad', 'if count > 4097 goto bad'),
            ('DiskOrder', 'dtOrder', 'call dtoAppend scratch stop dst 1', 'call dtoAppend scratch stop dst 0'),
            ('DiskOrder', 'dtoMerge_loop', 'q = q + 8', 'q = q + 16'),
            ('DiskOrder', 'dtOrder', 'call dtoAppend scratch stop pos 0', 'call dtoAppend scratch stop pos 1'),
            ('DiskPack', 'dtPack', 'if count > 4096 goto bad', 'if count > 4097 goto bad'),
            ('DiskPack', 'dtPack_loop', 'if slot >= count goto bad', 'if slot > count goto bad'),
            ('DiskPack', 'dtPack_loop', 'store8 seen 1', 'store8 seen 0'),
            ('DiskPack', 'dtPack_loop', 'flag = delta & 8191', 'flag = delta & 4095'),
            ('DiskPack', 'dtPack_loop', 'if total > cap goto bad', 'if total < cap goto bad'),
            ('DiskTree', 'dtTree', 'if x != len goto pack', 'if x > len goto pack'),
            ('RootBoot', 'rootLoad', 'if source == 2 goto verify', 'if source == 2 goto bare'),
            ('RootBoot', 'rootLoad', 'if source > 86 goto protocol', 'if source > 85 goto protocol'),
            ('RootBoot', 'rootLoad', 'if source > 86 goto protocol', 'if source > 87 goto protocol'),
            ('DiskKey', 'dtKey_loop', 'seen == 45', 'seen == 41'),
            ('DiskKey', 'dtKey_loop', 'seen == 47', 'seen == 43'),
            ('NvController', 'diskWindow', 'call fwRead ctx lba bytes page', 'call fwRead ctx off bytes page'),
            ('DiskTree', 'dtTree', 'return 82', 'return 2'),
            ('DiskTree', 'dtTree', 'return 83', 'return 2'),
            ('DiskTree', 'dtTree', 'return 84', 'return 2'),
            ('DiskTree', 'dtTree', 'return 85', 'return 2'),
            ('EfiLoad', 'efiStage', '0x100000 src EfiImageBytes', '0x100000 src 0x100000'),
            ('EfiLoad', 'efiStage', 'src = src + EfiImageBytes', 'src = src + 0x100000'),
            ('EfiLoad', 'efiLoad', 'expected = 0x200058', 'expected = 0x100058'),
            ('EfiLoad', 'efiLoad', 'alloc 2 2 EfiImagePages', 'alloc 2 2 256'),
            ('EfiLoad', 'efiLoad', 'free ptr EfiImagePages', 'free ptr 256'),
            ('EfiLoad', 'efiLoad', 'if ok != 1 goto release', 'if ok == 1 goto release'),
            ('EfiOptions', 'efiOptions', 'fn handle guid slot', 'fn guid handle slot'),
            ('EfiOptions', 'efiOptions', 'if base < stop goto bad', 'if base > stop goto bad'),
            ('EfiOptions', 'efiOptions', 'base + 1024', 'base + 512'),
            ('EfiOptions', 'efiOptions', 'base 13 Mbi_flags', 'base 9 Mbi_flags'),
            ('EfiText', 'efiOptionText', 'room = 2047', 'room = 2048'),
            ('EfiText', 'efiOptionText_loop', 'if c < 57344', 'if c < 57343'),
            ('EfiText', 'efiOptionText_loop', 'if room < 3', 'if room < 2'),
            ('EfiText', 'efiOptionText_loop', 'if c != 0 goto bad', 'if c == 0 goto bad'),
            ('EfiLoad', 'efiSnapshot', 'if stride < 40', 'if stride < 32'),
            ('EfiLoad', 'efiSnapshot', 'call efiInventory buffer n stride\nreturn x',
             'call efiInventory buffer n stride\nreturn 1'),
            ('EfiMap', 'efiBlock', 'if kind != 2', 'if kind != 7'),
            ('EfiMap', 'efiBlock', 'mbi = base << 12', 'mbi = base << 11'),
            ('EfiMap', 'efiBlock', 'if x != 4109 goto loader', 'if x != 13 goto loader'),
            ('EfiMap', 'efiBlock', 'bar = load64 mbi 88', 'bar = load32 mbi 88'),
            ('EfiMap', 'efiBlock', 'bar = bar >> 12', 'bar = bar >> 11'),
            ('EfiMap', 'efiBlock', 'if bar >= limit goto loader', 'if bar > limit goto loader'),
            ('EfiMap', 'efiBlock', 'pitch = load32 mbi 96', 'pitch = load32 mbi 100'),
            ('EfiMap', 'efiBlock', 'height = load32 mbi 104', 'height = load32 mbi 100'),
            ('EfiMap', 'efiBlock', 'stop = pitch * height', 'stop = pitch * pitch'),
            ('EfiMap', 'efiBlock', 'stop = stop + 4095', 'stop = stop + 4091'),
            ('EfiMap', 'efiBlock', 'stop = stop >> 12', 'stop = stop >> 13'),
            ('EfiMap', 'efiBlock', 'stop = bar + stop', 'stop = first + stop'),
            ('EfiMap', 'efiBlock', 'if first >= stop goto loader', 'if first > stop goto loader'),
            ('EfiMap', 'efiBlock', 'if kind != 11 goto bad', 'if kind != 7 goto bad'),
            ('EfiMap', 'efiBlock', 'if attr >= 0x8000000000000000 goto bad', 'if attr > 0x8000000000000000 goto bad'),
            ('EfiMap', 'efiBlock', 'if attr >= 0x8000000000000000 goto visit', 'if attr > 0x8000000000000000 goto visit'),
            ('EfiMap', 'efiBlock', 'if x < pages goto bad', 'if x < first goto bad'),
            ('EfiMap', 'efiBlock', 'limit 256 768 ok', 'limit 256 767 ok'),
            ('EfiMap', 'efiBlock', 'marks = marks + 512', 'marks = marks + 511'),
            ('EfiMap', 'efiBlock', 'top = base + 49152', 'top = base + 49151'),
            ('EfiMap', 'efiErase', 'left = 49664', 'left = 49152'),
            ('EfiMap', 'efiInventory', 'need = 49664', 'need = 49152'),
            ('EfiMap', 'efiInventory_scan', 'need = need - used', 'need = used - need'),
            ('EfiCover', 'efiCover', 'if ok != 1', 'if ok != 0'),
            ('EfiCover', 'efiCover_loop', 'store8 ptr 1', 'store8 ptr 0'),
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
            ('RootBoot', 'rootLoad', 'if source < 78 goto protocol', 'if source < 77 goto protocol'),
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
            ('BtMap', 'btAt', 'if x != whereAt goto misplaced', 'if x == whereAt goto misplaced'),
            ('BtMap', 'btPolicy', 'if c == 0 goto bad\nreturn 2', 'if c == 1 goto bad\nreturn 2'),
            ('BtMap', 'btAgree', 'gptEqual p q 4040', 'gptEqual p q 4032'),
            ('BtMap', 'btQuorum', 'btAt c 0x4000000000', 'btAt c 0x4000000'),
            ('BtMap', 'btQuorum', 'btAgree b c', 'btAgree b b'),
            ('BtMap', 'btSelect', 'if size < 0x4000001000', 'if size < 0x4000000000'),
            ('BtMap', 'btSelect', 'diskRead ctx 0x4000000000 c\nif ok != 1 goto bad',
             'diskRead ctx 0x4000000000 c\nif ok != 1 goto primary'),
            ('BtMap', 'btSelect', 'if x != size goto bad\nif s == a', 'if x > size goto bad\nif s == a'),
            ('BtMap', 'btOpen', 'btSelect ctx\nif s == 0 goto bad', 'btSelect ctx\nif s != 0 goto bad'),
            ('BtMap', 'btSuper', 'if x != whereAt goto bad', 'if x == whereAt goto bad'),
            ('BtMap', 'btSuper', '0xfffffffffffffc8c', '0xfffffffffffffc88'),
            ('BtMap', 'btRead', 'btVerify ctx off dst size', 'btVerify ctx off dst limit'),
            ('BtFile', 'bfItem', '0x8dbfc2d2', '0x8dbfc2d3'),
            ('BtFile', 'bfItem', 'if id < 256 goto bad', 'if id < 255 goto bad'),
            ('BtFile', 'bfIndex', 'if id != 7 goto regular', 'if id != 5 goto regular'),
            ('BtFile', 'btFile_component', 'call bfChecks ctx s', 'call bfChecks ctx ctx'),
            ('BtChecks', 'btRemember', 'if logical < frontier', 'if logical > frontier'),
            ('BtChecks', 'btVerify_scan', 'rootCrc ptr 4096', 'rootCrc ptr 4095'),
            ('BtChecks', 'btVerify_scan', 'if x != crc goto bad', 'if x == crc goto bad'),
            ('BtFrame', 'btTail_scan', 'if x != 0 goto bad', 'if x == 0 goto bad'),
            ('BtFrame', 'btInflate', 'if want > 131072', 'if want > 131073'),
            ('BtZip', 'bzWindow', 'if tail >= 4096', 'if tail > 4096'),
            ('BtZip', 'bzRegular', 'if disk > 131072', 'if disk > 131073'),
            ('BtZip', 'bzRegular', 'if n >= count', 'if n > count'),
            ('BtZip', 'bzRegular', 'if ok != ram goto bad', 'if ok == ram goto bad'),
            ('BtZip', 'bzRegular', 'ok = delta + n', 'ok = n + n'),
            ('BtFile', 'bfBlocks_sector', 'if x > n goto bad', 'if x < n goto bad'),
            ('RootGpt', 'gptSelect_scan', 'if root != 0', 'if root == 0'),
            ('RootGpt', 'rootPart', 'call gptTables h k a b', 'call gptTables h k a a'),
            ('BtMap', 'btLeaf', 'left = count - 1', 'left = count - 2'),
            ('BtMap', 'btLeaf_scan', 'if offset < floor', 'if offset > floor'),
            ('BtMap', 'btLeaf_scan', 'if seen != 7 goto bad', 'if seen != 3 goto bad'),
            ('BtMap', 'btLeaf_scan', 'btSame slot boot', 'btSame slot slot'),
            ('BtMap', 'btSame', 'n = 7', 'n = 6'),
            ('BtMap', 'btFollowing', 'x = load64 prev 40', 'x = load64 prev 24'),
            ('BtMap', 'btOpen', 'x = x - 17', 'x = x - 16'),
            ('BtStripe', 'btChunk', 'if kind == 34', 'if kind == 33'),
            ('BtStripe', 'btChunk', 'if second < y', 'if second > y'),
            ('BtStripe', 'btChunk', 'item + 96', 'item + 64'),
            ('BtPair', 'bpRead_loop', 'if ok != 1 goto bad', 'if ok == 1 goto bad'),
            ('BtPair', 'btPair', 'if mirror != 1', 'if mirror == 1'),
            ('BtPair', 'btPair_words', 'if a != b goto bad', 'if a == b goto bad'),
            ('BtMap', 'btLookup_scan', 'tag != kind', 'tag == kind'),
            ('BtMap', 'btChecksum', 'actual != expected', 'actual == expected'),
            ('BtFile', 'bfExtent', 'if x != off', 'if x == off'),
            ('RootDigest', 'rootMatch_compare', 'if x != y goto bad', 'if x == y goto bad'),
            ('RootBoot', 'rootLoad', 'if size != n', 'if size == n'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto stop', 'if ok == 1 goto stop'),
            ('RootBoot', 'rootLoad', 'if ok != 1 goto digest', 'if ok == 1 goto digest'),
            ('EfiLoad', 'efiStage', 'call efiCopy table src 72', 'call efiCopy table src 32'),
            ('EarlyFrame', 'earlyRecord_check', 'if left < total', 'if left > total'),
            ('EarlyFrame', 'earlyRecord_byteLoop', 'if name != 11', 'if name != 12'),
            ('EarlyFrame', 'earlySplit_record', 'if left < 110', 'if left < 109'),
            ('EarlyFrame', 'earlySplit_trailer', 'pos = pos + 124', 'pos = pos + 120'),
            ('EarlyFrame', 'earlySplit_pad', 'prefix | pos', 'prefix | left'),
            ('RootBoot', 'rootExpand', 'if prefix >= want', 'if prefix > want'),
            ('RootBoot', 'rootExpand', 'remain = n - start', 'remain = n - prefix'),
            ('RootBoot', 'rootExpand', 'plain = want - prefix', 'plain = want - start'),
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
                self.assertIn(pin, (d / 'EfiProfile.form').read_text())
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

    def test_coordinated_stale_window(self):
        # The changed source and plan agree. Repin their closure so that
        # only the independent admission or copy obligation can catch it.
        self.coordinated('EfiLoad', 'EfiPlan', (
            ('efiWindowCopies', ('EfiImageBytes 0x200000', 'EfiImageBytes 0x100000'),
             ('imageBytes := lit 0x200000', 'imageBytes := lit 0x100000')),
            ('efiWindowAdmission', ('EfiImagePages 512', 'EfiImagePages 256'),
             ('lowPages := lit 0x200', 'lowPages := lit 0x100')),
            ('efiWindowCopies', ('efiCopy table src 72', 'efiCopy table src 32'),
             ('imageBytes) (lit 0x48)', 'imageBytes) (lit 0x20)')),
            ('efiWindowAdmission', ('store64 base status 200', 'store64 base status 160'),
             ('write64 base (lit 0xc8) source', 'write64 base (lit 0xa0) source')),
            ('efiWindowAdmission', ('if ok != 1 goto release', 'if ok != 2 goto release'),
             ('eq valid one fetch release', 'eq valid two fetch release')),
            ('efiWindowAdmission', ('expected = 0x200058', 'expected = 0x200030'),
             ('eq extent (lit 0x200058)', 'eq extent (lit 0x200030)')),
        ))

    def test_coordinated_map(self):
        self.coordinated('EfiMap', 'EfiMapPlan', (
            ('efiBalance', ('if need != 0 goto bad', 'if need != 1 goto bad'),
             ('let complete := eq need z', 'let complete := eq need (lit 0x1)')),
        ))
        self.coordinated('EfiCover', 'EfiCoverPlan', (
            ('efiCoverGuard', ('if v != 0 goto bad', 'if v != 1 goto bad'),
             ('read8 ptr z (fun (v : V) => eq v z', 'read8 ptr z (fun (v : V) => eq v one')),
        ))

    def test_mirror_certificates(self):
        # Both descriptions silently discard C when all three are valid.
        self.coordinated('BtMap', 'BtBallot', (
            ('btPolicyChecked', ('return 3', 'return 1'), ('lit 0x3', 'lit 0x1')),
        ))
        self.coordinated('DiskTree', 'DiskLayout', (
            ('diskLayoutChecked', None, ('dlFirstRow : W64 := 0x20000', 'dlFirstRow : W64 := 0x21000')),
        ))

    def coordinated(self, module, model, cases):
        for law, body, plan in cases:
            with self.subTest(law=law), tempfile.TemporaryDirectory(dir=self.work) as tmp:
                d = Path(tmp)
                for mod in (*efi.MODULES, *efi.DEPS, 'EfiProfile'):
                    shutil.copy(self.k / (mod + '.form'), d)
                profile = d / 'EfiProfile.form'
                pins = {mod: closure(d, mod) for mod in efi.MODULES}
                for mod, edit in [(module, body), (model, plan)]:
                    if edit is None:
                        continue
                    before, after = edit
                    source = d / (mod + '.form')
                    code = source.read_text()
                    self.assertEqual(code.count(before), 1)
                    source.write_text(code.replace(before, after))
                # Shared certificates such as DiskLayout affect multiple closures.
                text = profile.read_text()
                for mod, pin in pins.items():
                    current = closure(d, mod)
                    if current != pin:
                        self.assertIn(pin, text)
                        text = text.replace(pin, current)
                self.assertNotEqual(pins[module], closure(d, module))
                profile.write_text(text)
                arg = '2:' + efi.digest(profile.read_bytes()) + ' ' + ' '.join(efi.MODULES)
                res = subprocess.run([self.root / 'form', '--assembly', '--architecture', arg,
                                      module + '.form', 'test.s'], cwd=d, capture_output=True, timeout=60)
                self.assertNotEqual(res.returncode, 0)
                self.assertIn(('declaration ' + law + ' failed type checking').encode(),
                              res.stderr + res.stdout)
                self.assertFalse((d / 'test.s').exists())

    def test_frames(self):
        self.assertEqual(efi_guest.ROOT_ERRORS[78 - 65:], (
            'direct root options', 'firmware disk', 'root PARTUUID', 'disk Btrfs',
            'disk subvolume', 'disk inode or data', 'disk directory', 'disk archive', 'root UUID'))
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
