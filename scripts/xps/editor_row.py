"""Validate one row-aligned synthetic panel read, including stride padding."""
import hashlib
import re

if __package__:
    from . import text_screen
else:
    import text_screen


_STRIDE = 12288


def check(raw: bytes, text: str) -> dict:
    if type(raw) is not bytes or len(raw) != 16 * _STRIDE:
        raise ValueError('invalid editor row size or type')
    if (type(text) is not str or not re.fullmatch(
            '[a-wyz]x[a-wyz]{2}|[a-wyz]{2}[A-WYZ][a-wyz]', text)
            or len(set(text.lower())) != 4):
        raise ValueError('invalid editor challenge')
    font = text_screen._FONT
    if hashlib.sha256(font).hexdigest() != text_screen._FONT_SHA256:
        raise ValueError('terminal font reference changed')

    digest = hashlib.sha256()
    for y in range(16):
        expected = bytearray(_STRIDE)
        if 1 <= y <= 14:
            for col, char in enumerate(text):
                bits = font[7 * (ord(char) - 32) + (y - 1) // 2] - 48
                for x in range(1, 6):
                    if bits & (32 >> x):
                        p = 4 * (8 * col + x)
                        expected[p:p + 3] = b'\xff' * 3
        row = raw[y * _STRIDE:(y + 1) * _STRIDE]
        if row != expected:
            raise ValueError(f'editor mismatch at scan line {y}')
        # All accepted pixels are monochrome, so BGR equals RGB.
        rgb = bytearray(row[:640 * 4])
        del rgb[3::4]
        digest.update(rgb)
    return dict(pixels=10240, text_sha256=digest.hexdigest())
