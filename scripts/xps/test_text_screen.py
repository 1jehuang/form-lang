"""Synthetic console fixtures, no guest or capture required."""
import hashlib
from pathlib import Path
import re
import unittest
from unittest.mock import patch

if __package__:
    from . import text_screen as screen
else:
    import text_screen as screen


SOURCE = Path(__file__).resolve().parents[1] / 'kernel/TtyJob.form'
TABLES = re.findall(rb'^string vtFont "([^"\n]*)"$', SOURCE.read_bytes(), re.M)


def fixture(answer='abCd', width=640, top=48):
    raster = bytearray(b'\x33' * (width * 480 * 3))
    roi = bytearray()
    lines = ['tty> ' + answer, 'OK ' + answer] + [''] * 23
    for line in lines:
        strips = [bytearray() for _ in range(7)]
        for char in line.ljust(80):
            offset = (ord(char) - 32) * 7
            for strip, code in zip(strips, TABLES[0][offset:offset + 7]):
                for bit in f'0{code - 48:05b}00':
                    strip.extend(b'\xff' * 3 if bit == '1' else bytes(3))
        roi.extend(bytes(1920) + b''.join(s * 2 for s in strips) + bytes(1920))
    for y in range(400):
        start = (top + y) * width * 3
        raster[start:start + 1920] = roi[y * 1920:(y + 1) * 1920]
    return f'P6\n{width} 480\n255\n'.encode() + raster, hashlib.sha256(roi).hexdigest()


class Console(unittest.TestCase):
    def test_reference(self):
        self.assertEqual(TABLES, [screen._FONT])
        self.assertEqual(len(screen._FONT), 95 * 7)
        self.assertEqual(hashlib.sha256(TABLES[0]).hexdigest(),
                         '03339b683d121d574464280c096f5f3714e53a01a30aa0f9c1647d5e240519a2')
        image, _ = fixture()
        with patch.object(screen, '_FONT', screen._FONT[:-1] + b'1'):
            self.assertRaisesRegex(ValueError, 'font', screen.check, image, 'abCd')

    def test_success(self):
        for answer, width in [('abCd', 640), ('zyWv', 801)]:
            image, digest = fixture(answer, width)
            self.assertEqual(screen.check(image, answer), dict(
                width=width, height=480, text_sha256=digest, pixels=256000))

    def test_challenge(self):
        image, _ = fixture()
        for bad in ('aaCd', 'abAd', 'xbCd', 'abXd', 'abcd', 'AbCd', 'abCD',
                    'abCé', 'abCd\n', 'abC', None, b'abCd'):
            self.assertRaisesRegex(ValueError, 'challenge', screen.check, image, bad)
        self.assertRaisesRegex(ValueError, 'mismatch', screen.check, image, 'abCe')
        self.assertRaises(ValueError, screen.check, fixture(top=49)[0], 'abCd')

    def test_damage(self):
        image, _ = fixture()
        for x, y in [(0, 48), (2, 49), (41, 54), (30, 70), (639, 79),
                     (0, 80), (400, 300), (639, 447)]:
            for channel in range(3):
                damaged = bytearray(image)
                damaged[3 * ((y - 480) * 640 + x) + channel] ^= 1
                self.assertRaises(ValueError, screen.check, bytes(damaged), 'abCd')

    def test_format(self):
        image = b'P6\n640 480\n255\n' + bytes(640 * 480 * 3)
        self.assertEqual(screen.geometry(image), (640, 480))
        for bad in (None, bytearray(image), image[:-1], image + b'\n',
                    image.replace(b'255', b'256'), image.replace(b'640', b'0640'),
                    image.replace(b'P6', b'P3'), image.replace(b' ', b'  ')):
            self.assertRaises(ValueError, screen.geometry, bad)
        for w, h in [(639, 480), (640, 479), (4097, 480), (640, 2161)]:
            bad = f'P6\n{w} {h}\n255\n'.encode() + bytes(w * h * 3)
            self.assertRaises(ValueError, screen.geometry, bad)


if __name__ == '__main__':
    unittest.main()
