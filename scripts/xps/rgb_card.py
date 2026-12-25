"""Observe the FrameProbe card in a regular QEMU P6 screendump."""
import hashlib
import re


def check(image: bytes) -> dict:
    if not isinstance(image, bytes):
        raise ValueError('expected P6 bytes')
    header = re.match(rb'P6\n([1-9][0-9]{2,3}) ([1-9][0-9]{2,3})\n255\n', image)
    if not header:
        raise ValueError('invalid P6 header')
    width, height = map(int, header.groups())
    if not (640 <= width <= 4096 and 480 <= height <= 2160):
        raise ValueError('unsupported geometry')
    if len(image) != header.end() + width * height * 3:
        raise ValueError('incorrect raster length')

    digest = hashlib.sha256()
    for y in range(32):
        start = header.end() + 3 * ((32 + y) * width + 32)
        row = image[start:start + 64 * 3]
        # FrameProbe stores B,G,R,0 in memory. P6 carries R,G,B.
        expected = bytes(c for x in range(64)
                         for c in (16 + 3*x, 32 + 5*y, 224 - x - y))
        if row != expected:
            raise ValueError(f'RGB mismatch at screen row {32 + y}')
        digest.update(row)
    return dict(width=width, height=height, card_sha256=digest.hexdigest(), pixels=2048)
