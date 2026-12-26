"""Inert editor row fixtures cross-checked against the P6 oracle."""
import hashlib
import unittest
from unittest.mock import patch

if __package__:
    from . import editor_row, text_screen
else:
    import editor_row, text_screen


def fixture(text):
    pixels = bytearray(640 * 16)
    for col, char in enumerate(text):
        start = (ord(char) - 32) * 7
        for i, code in enumerate(text_screen._FONT[start:start + 7]):
            for y in (2 * i + 1, 2 * i + 2):
                p = y * 640 + col * 8 + 1
                pixels[p:p + 5] = bytes(255 * int(b) for b in f'{code - 48:05b}')
    raw = bytearray(16 * 12288)
    for y in range(16):
        for c in range(3):
            p = y * 12288 + c
            raw[p:p + 2560:4] = pixels[y * 640:(y + 1) * 640]
    return bytes(raw), b''.join(bytes([v]) * 3 for v in pixels)


class EditorRow(unittest.TestCase):
    def test_reference(self):
        for text in ('axbd', 'abCd', 'zxyw', 'zyWa'):
            raw, rgb = fixture(text)
            image = b'P6\n640 480\n255\n' + bytes(48 * 1920) + rgb + bytes(416 * 1920)
            text_screen._check(image, (text,))
            self.assertEqual(editor_row.check(raw, text), dict(
                pixels=10240, text_sha256=hashlib.sha256(rgb).hexdigest()))

    def test_pixels(self):
        raw, _ = fixture('axbd')
        white = raw.index(255)
        for p in (0, white, white + 1, white + 2, white + 3, 2559, 2560,
                  8 * 12288 + 639 * 4, 11520, len(raw) - 1):
            bad = bytearray(raw)
            bad[p] ^= 1
            self.assertRaises(ValueError, editor_row.check, bytes(bad), 'axbd')
        for text in (' axbd', 'axbdq', 'abCd', ''):
            self.assertRaises(ValueError, editor_row.check, fixture(text)[0], 'axbd')

    def test_challenges(self):
        raw, _ = fixture('axbd')
        for text in ('abcd', 'axBd', 'abXd', 'abAd', 'axba', 'xxbd', 'axxb',
                     'aXbd', 'axbd ', 'axb', 'axbd\n', 'axbＤ', 'ax\0d', '',
                     None, b'axbd', ['axbd'], type('Answer', (str,), {})('axbd')):
            data = fixture(text)[0] if type(text) is str and text.isprintable() and text.isascii() else raw
            self.assertRaises(ValueError, editor_row.check, data, text)

    def test_geometry_and_types(self):
        raw, _ = fixture('abCd')
        for bad in (raw[:-1], raw + b'\0', bytes(16 * 11520), bytearray(raw),
                    memoryview(raw), None, type('Read', (bytes,), {})(raw)):
            self.assertRaises(ValueError, editor_row.check, bad, 'abCd')

    def test_font_pin(self):
        raw, _ = fixture('axbd')
        with patch.object(text_screen, '_FONT', text_screen._FONT[:-1]):
            self.assertRaises(ValueError, editor_row.check, raw, 'axbd')


if __name__ == '__main__':
    unittest.main()
