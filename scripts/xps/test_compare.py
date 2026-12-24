"""Reject incomplete, echoed, reordered and stale VM receipts."""
from pathlib import Path
import os
import shutil
import subprocess
import tempfile
import unittest

if __package__:
    from . import compare, efi_kernel as efi, guest_build
    from .test_efi_kernel import closure
else:
    import compare
    import efi_kernel as efi
    import guest_build
    from test_efi_kernel import closure


class Receipts(unittest.TestCase):
    def test_status(self):
        rows = [f'BOOT {k}={i:016x}\r\n'.encode() for i, k in enumerate(compare.KEYS, 1)]
        rows[2] = b'BOOT opath_sys=ffffffffffffffea\r\n'
        done = b'FORM CONTROL DONE\r\n'
        out = b''.join(rows)
        self.assertEqual(compare.records(out + done)['opath_sys'], -22)
        for bad in (out, out + rows[0] + done, b''.join(reversed(rows)) + done,
                    out.replace(rows[3], rows[4]) + done, out + b'echo ' + done):
            with self.assertRaises(ValueError):
                compare.records(b'Linux boot\r\n' + bad)

    def test_service(self):
        prefix = b'systemd running in system mode\r\n[ OK ] Reached target Form control target.\r\n'
        result = b'FORM PID1 TARGET 42\r\nFORM CONTROL DONE\r\n'
        self.assertTrue(compare.service(prefix + result))
        for bad in (result, prefix, prefix + b'ExecStart=' + result,
                    prefix + result.replace(b'42', b'1'), prefix + result[:-2]):
            self.assertFalse(compare.service(bad))

    def test_observer(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            work = Path(tmp)
            root = guest_build.snapshot(work)
            data = efi.observer(root, work)
            self.assertEqual(data, (work / 'boot.elf').read_bytes())
            self.assertFalse((work / 'boot.elf').stat().st_mode & 0o111)
            src = Path(__file__).resolve().parent
            for file, old, new in [('BootProbe', 'call raw 102', 'call raw 104'),
                                   ('BootProbe', 'pid != 1', 'pid != 2'),
                                   ('BootPlans', 'sys (lit 0x66)', 'sys (lit 0x68)')]:
                with self.subTest(old=old), tempfile.TemporaryDirectory(dir=tmp) as d:
                    stage = Path(d)
                    for name in ('BootEntry', 'BootProbe', 'BootContract', 'BootPlans', 'SleepLayout', 'XpsWords'):
                        shutil.copy(src / (name + '.form'), stage)
                    item = stage / (file + '.form')
                    item.write_text(item.read_text().replace(old, new))
                    profile = stage / 'BootContract.form'
                    profile.write_text(profile.read_text().replace(closure(src, 'BootProbe'),
                                                                  closure(stage, 'BootProbe')))
                    pin = '2:' + efi.digest(profile.read_bytes()) + ' BootEntry BootProbe'
                    res = subprocess.run([root / 'form', '--assembly', '--architecture', pin,
                                          'BootProbe.form', 'bad.s'], cwd=d, capture_output=True, timeout=30)
                    self.assertNotEqual(res.returncode, 0)
                    self.assertIn(b'ArchFlow_observe', res.stderr + res.stdout)


if __name__ == '__main__':
    unittest.main()
