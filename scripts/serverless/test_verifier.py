"""Compare the staged compiled checker with the independently interpreted source."""
from pathlib import Path
import struct
import subprocess
import unittest

from paired import ROOT, encode


class Verifier(unittest.TestCase):
    def setUp(self):
        self.baseline = bytearray((ROOT / '.lake/serverless/paired.elf').read_bytes())
        self.baseline[0x8000:0x8000+2072] = encode(41, b'\x01', 1)
        self.baseline[0x12000:0x12000+2072] = encode(0, b'\x02', 1)

    def compare(self, raw, expected=None, mode='--predict'):
        # Skip the envelope check to directly test rejection by the Form checker
        # (check.py) against the legacy compiled formcheck. No modified image is executed.
        verdicts = []
        for cmd in [['python3', 'scripts/kpages/check.py', '--no-envelope', '/dev/stdin'],
                    [str(ROOT / '.lake/build/bin/formcheck')]]:
            run = subprocess.run([*cmd, mode], input=raw, cwd=ROOT,
                                 capture_output=True, timeout=40)
            self.assertEqual(run.returncode, 1 if expected is None else 0, run.stderr)
            if expected is not None:
                self.assertEqual(run.stdout, expected)
            # Rejection wording differs (Form names the failing check), so compare verdicts and output.
            verdicts.append((run.returncode, run.stdout))
        self.assertEqual(*verdicts)

    def test_predictions(self):
        self.compare(self.baseline, b'42\n255\n')
        for arg, data, gas, want in [(0, b'', 0, b'0'), (255, bytes([1])*256, 256, b'255'),
                                     (1, b'\x01', 0, b'invalid'), (1, b'\xff', 1, b'invalid')]:
            with self.subTest(length=len(data), gas=gas):
                self.baseline[0x8000:0x8000+2072] = encode(arg, data, gas)
                self.compare(self.baseline, want + b'\n255\n')

    def test_exact_wire(self):
        expected = (b'0000000000201000 0000000000000001 000000000000002a \n'
                    b'0000000000202000 0000000000000001 00000000000000ff \n'
                    b'FORM BOOT DONE\n')
        self.compare(self.baseline, expected, '--wire')
        self.compare(self.baseline, expected, '--service-wire')
        for off in [0x1383, 0x2010, 0x2031, 0x2044, 0x1d94]:
            data = self.baseline.copy()
            data[off] ^= 1
            self.compare(data, mode='--wire')

    def test_service_profile(self):
        # Input and timer mutations must be
        # rejected independently of the outer digest and diagnostic mode.
        for offset, word in [(0x8010, 0), (0x8010, 2), (0x8018, 0x101),
                             (0x12000, 1), (0x12018, 1), (0x12010, 0),
                             (0xa028, 2), (0x14028, 4)]:
            with self.subTest(offset=hex(offset), value=word):
                raw = self.baseline.copy()
                struct.pack_into('<Q', raw, offset, word)
                self.compare(raw, mode='--service-wire')

    def test_rejection(self):
        for offset in (0x8000, 0x8008, 0x8010, 0x12008, 0x19050, 0x7008, 0xa008, 0x19034):
            with self.subTest(offset=hex(offset)):
                raw = self.baseline.copy()
                struct.pack_into('<Q', raw, offset, 257)
                self.compare(raw)
