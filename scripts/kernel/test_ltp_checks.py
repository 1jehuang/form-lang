"""Transcript controls only. Never launch a guest or a supplied ELF here."""
from pathlib import Path
import unittest

from ltp_checks import command, passed


GOOD = '''tst_test.c:1733: TINFO: LTP version: 20240524
read01.c:24: TPASS: read(2) returned 512

Summary:
passed   1
failed   0
broken   0
skipped  0
warnings 0
'''


class LtpChecks(unittest.TestCase):
    def test_complete(self):
        self.assertTrue(passed('read01', 0, GOOD))
        self.assertFalse(passed('pipe01', 0, GOOD))
        for status in (-9, 1, 2, 4, 32):
            self.assertFalse(passed('read01', status, GOOD))

    def test_fail_and_skip_even_with_pass(self):
        for tag in ('TFAIL', 'TCONF', 'SKIP', 'TBROK', 'TWARN', 'BROK', 'WARN'):
            with self.subTest(tag=tag):
                bad = f'read01.c:25: {tag}: control\n' + GOOD
                self.assertFalse(passed('read01', 0, bad))
                self.assertFalse(passed('read01', 0, GOOD.replace('TPASS', tag)))

    def test_inconsistent_evidence(self):
        for old, new in [('512', '0'), ('20240524', 'other'), ('TPASS', 'TINFO'),
                         ('passed   1', 'passed   2'), ('failed   0', 'failed   1'),
                         ('broken   0', 'broken   1'), ('skipped  0', 'skipped  1'),
                         ('warnings 0', 'warnings 1')]:
            with self.subTest(old=old):
                self.assertFalse(passed('read01', 0, GOOD.replace(old, new)))
        self.assertFalse(passed('read01', 0, GOOD.split('Summary:')[0]))
        self.assertFalse(passed('read01', 0, GOOD + GOOD))

    def test_guest_elf_only(self):
        binary = Path('/external/bin/read01')
        for backend in ('tcg', 'kvm'):
            self.assertEqual(command(backend, 'kernel', binary, None),
                             ['kernel', '--' + backend, '--memory', '256',
                              '--elf', '/read01', binary, '--elf', '/bin/sh', '/bin/sh',
                              '--', '/bin/sh', '-c', '"$1"; status=$?; exit "$status"', 'init', '/read01'])


if __name__ == '__main__':
    unittest.main()
