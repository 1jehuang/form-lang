"""Check the executable user shim guard independently of the envelope hash."""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[2]


class Shim(unittest.TestCase):
    def test_mutations(self):
        raw = (ROOT / '.lake/serverless/paired.elf').read_bytes()
        for off in (0x19000, 0x19010, 0x19034, 0x19039, 0x19040, 0x19043):
            with self.subTest(off=hex(off)):
                mutated = bytearray(raw)
                mutated[off] ^= 1
                r = subprocess.run(['python3', 'scripts/kpages/check.py', '--no-envelope', '/dev/stdin'],
                                   cwd=ROOT, input=mutated, capture_output=True, timeout=30)
                self.assertEqual(r.returncode, 1)
                self.assertIn(b'FAIL: invalid user shim', r.stderr)
