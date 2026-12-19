"""Focused raw-image regressions for a built Form checkout."""
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory
import unittest

from form_objects import ROOT, checked_fixture, with_image_claim


class ImageClaimTests(unittest.TestCase):
    def test_invalid_image(self):
        for image in (b'', bytes(31), bytes(33)):
            with self.assertRaises(ValueError):
                with_image_claim('L 6 9', image)
        with self.assertRaises(ValueError):
            with_image_claim('def other := @image', bytes(32))

    def test_transport(self):
        # Independent PC-order rows, including a full-width literal.
        text = 'S L 6 9\n' * 127 + 'L 6 18446744073709551615'
        image = struct.pack('<4Q', 0, 6, 9, 0) * 127 + struct.pack('<4Q', 0, 6, 2**64 - 1, 0)
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = root / 'sample.form'
            for index, expected in enumerate((image, image[:-8] + bytes([1]) + bytes(7))):
                source.write_text(with_image_claim(text, expected))
                out = root / f'{index}.bin'
                result = subprocess.run(['./form', '--kind', 'form', source, out], cwd=ROOT,
                                        capture_output=True, text=True)
                if index:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertFalse(out.exists())
                else:
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(out.read_bytes(), image)

    def test_fixture(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            ref = root / 'reference'
            ref.mkdir()
            image = struct.pack('<4Q', 0, 6, 9, 0)
            (ref / 'sample.bin').write_bytes(image)
            linked = root / 'expected.form'
            linked.write_text(with_image_claim('L 6 9', image))
            subprocess.run(['./form', '--object', 'sample', linked, ref / 'sample.o'],
                           cwd=ROOT, check=True)
            source = root / 'sample.form'
            source.write_text('L 7 9')
            with self.assertRaisesRegex(RuntimeError, 'ISA check failed'):
                checked_fixture(root, 'sample', source)
            self.assertFalse((root / 'sample.o').exists())
            source.write_text('L 6 9')
            log = checked_fixture(root, 'sample', source)
            self.assertIn('checked fixture_image by term', log.splitlines())
            self.assertEqual(source.read_text(), 'L 6 9')
            self.assertEqual((root / 'sample.bin').read_bytes(), image)
            self.assertEqual((root / 'sample.o').read_bytes(), (ref / 'sample.o').read_bytes())


if __name__ == '__main__':
    unittest.main()
