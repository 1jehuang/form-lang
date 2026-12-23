"""Check placed leaf objects against their literal ISA and emitted bytes."""
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from form_objects import ROOT, with_image_claim


class ObjectHomes(unittest.TestCase):
    def test_placement(self):
        form = Path(os.environ.get('FORM', ROOT / 'form')).absolute()
        gate = ROOT / 'scripts/kernel/machine/check.sh'
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            src, rows, obj = (work / name for name in ('leaf.form', 'rows', 'leaf.o'))
            rows.write_bytes(struct.pack('<8Q', 0, 7, 9, 0, 1, 6, 0, 7))
            src.write_text(with_image_claim('S L 7 9\nP 6 0 7', rows.read_bytes()))

            def check(homes, error=None):
                args = ['--homes', homes] if homes else []
                run = subprocess.run(['bash', gate, form, 'object', *args, rows, obj,
                                      'leaf', '0', '6'], text=True, capture_output=True)
                if error:
                    self.assertNotEqual(run.returncode, 0, homes)
                    self.assertIn(error, run.stderr, run.stderr)
                else:
                    self.assertEqual(run.returncode, 0, run.stderr)
                    self.assertIn('checked scalar object leaf', run.stdout)

            proof = 'machine proof rejected: scalar object'
            for homes in (None, '6:rax,7:r10', 'stack'):
                args = ['--homes', homes] if homes else []
                subprocess.run([form, '--object', 'leaf', '--return', '6', *args, src, obj],
                               cwd=work, check=True)
                check(homes)
                if not homes:
                    continue
                if homes == 'stack':
                    check('7:r10', 'wrong prologue mode')
                    offset = 64 + 46 + 13  # First store's frame displacement.
                else:
                    check('7:r10')
                    check('7:r11', proof)
                    check(None, proof)
                    for bad in ('07:r10', '7:r10,', '7:r10,7:r10', '7:rdi', '0:rsi',
                                '7:rsp', '1:rsi', '6:r11', '7:rax', '7:r10,6:r10', r'7:r1\060'):
                        check(bad, 'object input:')
                    offset = 64 + 20 + 1  # movabs destination R10 -> R11.
                image = bytearray(obj.read_bytes())
                image[offset] ^= 8 if homes == 'stack' else 1
                obj.write_bytes(image)
                check(homes, proof)
                obj.unlink()


if __name__ == '__main__':
    unittest.main()
