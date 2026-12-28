"""Executable, work, and Form contract negatives for the returning EFI program."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

if __package__:
    from . import firmware_boot
    from . import workbench as wb
else:
    import firmware_boot
    import workbench as wb

efi = wb.efi
ROOT = wb.HERE.parents[1]
# One independent change per unit. Rebind the exact source closure in
# each case and require a semantic refusal, not a mismatch of source pins.
BAD = {
    'DeskEntry': ('movq %rax,72(%rsp)', 'movq %rax,64(%rsp)', None),
    'CoreMap': ('v = flags & 1', 'v = flags & 2', 'cmMap_scan'),
    'NvmIdentify': ('if last < fmt', 'if fmt < last', 'niqSize'),
    'AcpiMap': ('call atSum p 20', 'call atSum p 19', 'atChecks'),
    'MpRoster': ('if flags != 7', 'if flags != 6', 'mrIndex_scan'),
    'FrameTile': ('i = i + 1\n', 'i = i + 2\n', 'ftBand_paint'),
    'NvmPacket': ('flags = 28', 'flags = 12', 'npMake'),
    'GptRead': ('a = span + 2', 'a = span + 1', 'grHeader_check'),
    'DeskText': ('x = call grCrc p len 16', 'x = call grCrc p len 15', 'dsTable'),
    'DeskNvm': ('if flags != 11', 'if flags != 9', 'dsNamespace'),
    'DeskParts': ('if last < stop', 'if last < start', 'dsSlot'),
    'DeskCpu': ('if result != v', 'if result == v', 'dsRoster'),
    'DeskRun': ('if i == bsp', 'if i != bsp', 'dsWorker'),
    'DeskGop': ('store64 args 1024 72', 'store64 args 512 72', 'dsBlt'),
    'DeskMain': ('polls = polls - 1', 'polls = polls + 1', 'dsMenu_loop'),
}


class Workbench(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name).resolve()
        cls.image = wb.application(ROOT, cls.work)
        cls.elf = (cls.work / 'boot.elf').read_bytes()
        cls.text = wb.checked_text(cls.elf)

    def test_repinned(self):
        self.assertEqual(tuple(BAD), wb.MODULES)
        for name, (old, new, target) in BAD.items():
            with self.subTest(module=name):
                directory = self.work / name
                directory.mkdir()
                src = wb.stage(ROOT, directory)
                path = src / (name + '.form')
                before = path.read_text()
                self.assertEqual(before.count(old), 1)
                path.write_text(before.replace(old, new))
                closure = ((name, 'DeskLayout', 'SleepLayout') if name == 'DeskEntry' else
                           (name, name + 'Plan', 'XpsWords'))
                h = sha256()
                for unit in closure:
                    h.update(unit.encode() + b'\0' + (src / (unit + '.form')).read_bytes() + b'\0')
                profile = src / 'DeskFirmware.form'
                lines = profile.read_text().splitlines()
                index, = [i for i, line in enumerate(lines) if line.startswith(f'module {name} ')]
                lines[index] = f'module {name} {h.hexdigest()}'
                profile.write_text('\n'.join(lines) + '\n')
                pin = efi.digest(profile.read_bytes())
                self.assertNotEqual(pin, wb.PROFILE)
                key = f'2:{pin}:{efi.DESK_APPROVAL} ' + ' '.join(wb.MODULES)
                out = directory / 'units'
                out.mkdir()
                result = subprocess.run([ROOT / 'form', '--assembly-set', '--architecture', key,
                                         src / 'DeskEntry.form', out], cwd=directory,
                                        capture_output=True, env={}, timeout=60)
                log = result.stdout + result.stderr
                self.assertEqual(result.returncode, 1, log[-360:])
                message = (f'ArchFlow_{target} failed type checking'.encode() if target else
                           b'invalid, cyclic or excessive architecture flow')
                self.assertIn(message, log, log[-360:])
                self.assertFalse(list(out.iterdir()))

    def test_application(self):
        for at in (1024, 1024 + wb.RAW_SIZE, 1024 + wb.RX_SIZE - 1,
                   1024 + wb.RX_SIZE, len(self.image) - 512 + 8):
            changed = bytearray(self.image)
            changed[at] ^= 1
            with self.subTest(offset=at), self.assertRaises(ValueError):
                efi._check_pe(bytes(changed), self.text, wb.LABELS, wb.RX_SIZE, wb.RAW_SIZE, wb.ADAPTER)
        for at in (4096, 4096 + wb.RAW_SIZE, 0x6000, 0x6008):
            changed = bytearray(self.elf)
            changed[at] ^= 1
            with self.subTest(offset=at), self.assertRaises(ValueError):
                wb.checked_text(changed)

    def test_publish(self):
        directory = self.work / 'publish'
        directory.mkdir()
        with self.assertRaisesRegex(ValueError, 'unapproved'):
            wb.publish(directory, self.image[:-1])
        self.assertFalse(list(directory.iterdir()))
        output = wb.publish(directory, self.image)
        self.assertEqual(output.read_bytes(), self.image)
        output.write_bytes(b'old')
        with self.assertRaises(FileExistsError):
            wb.publish(directory, self.image)
        self.assertEqual(output.read_bytes(), b'old')
        self.assertEqual(list(directory.iterdir()), [output])
        nested = directory / 'nested'
        nested.mkdir()
        (nested / output.name).symlink_to(output)
        with self.assertRaises(FileExistsError):
            wb.publish(nested, self.image)
        self.assertEqual(output.read_bytes(), b'old')

    def test_transcript(self):
        ok = (b'Form Workbench / UEFI x64\r\nRead-only NVMe | no disk or boot-variable writes\r\n'
              b'CPUs online: 1\r\nNVMe read stage: 0\r\nWorkers rendered: 1\r\nGraphics readback: 1\r\n'
              b'[D]isk [P]artitions [V]ideo [C]PUs [Q]uit\r\nFirmware console ready\r\n'
              b'No verified partition table\r\nWorkers rendered: 1\r\nGraphics readback: 1\r\n'
              b'CPUs online: 1\r\nNVMe read stage: 0\r\nReturn to firmware\r\n'
              b'BdsDxe: starting Boot001B "BootManagerMenuApp"')
        self.assertEqual(firmware_boot.receipt(ok, 1, 0, 'none')['stage'], 0)
        for bad in (ok + ok, ok[:-2], ok + b'Exception',
                    ok.replace(b'rendered: 1', b'rendered: 4', 1),
                    ok.replace(b'CPUs online: 1\r\n', b'', 1),
                    ok.replace(b'read stage: 0', b'read stage: 8'),
                    ok.replace(b'Graphics readback: 1', b'Graphics readback: 0')):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                firmware_boot.receipt(bad, 1, 0, 'none')

    def test_work(self):
        parts = [(self.work / 'checked' / (n + '.s')).read_bytes() for n in wb.MODULES]
        report = (self.work / 'boot.work').read_bytes()
        efi._work('DeskFirmware', parts, report)
        for altered, stale in ((parts[::-1], report), (parts[:-1], report), (parts, report[:-1])):
            with self.assertRaisesRegex(ValueError, 'wrong boot assembly or work'):
                efi._work('DeskFirmware', altered, stale)

    def test_machine(self):
        body = bytearray(self.elf)
        body[4096+wb.RAW_SIZE] ^= 1
        bad = self.work / 'wrong.elf'
        bad.write_bytes(body)
        result = subprocess.run(['bash', self.work / 'q/machine/check.sh', ROOT / 'form',
                                 'linux', bad, ','.join(wb.MODULES)], cwd=self.work, capture_output=True,
                                env={'LC_ALL': 'C', 'PATH': '/usr/bin:/bin', 'TMPDIR': str(self.work)},
                                timeout=120)
        self.assertEqual(result.returncode, 1)
        self.assertIn(b'Bound1 failed type checking', result.stdout + result.stderr)


if __name__ == '__main__':
    unittest.main()
