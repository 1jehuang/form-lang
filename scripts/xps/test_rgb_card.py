import hashlib
import unittest

if __package__:
    from .rgb_card import check
else:
    from rgb_card import check


def sample(w=640, h=480, bgr=False):
    image = bytearray(f'P6\n{w} {h}\n255\n', 'ascii')
    base = len(image)
    image.extend(bytes(w*h*3))
    card = bytearray()
    for j in range(32):
        pos = base + ((32+j)*w + 32)*3
        for i in range(64):
            pixel = bytes((224-i-j, 32+j*5, 16+i*3))
            rgb = pixel if bgr else pixel[::-1]
            image[pos:pos+3] = rgb
            card.extend(rgb)
            pos += 3
    return bytes(image), hashlib.sha256(card).hexdigest()


class CardTest(unittest.TestCase):
    def test_bounds_and_digest(self):
        for w, h in [(640, 480), (1366, 768), (4096, 2160)]:
            image, digest = sample(w, h)
            self.assertEqual(check(image), dict(width=w, height=h, pixels=2048,
                                                card_sha256=digest))

    def test_geometry(self):
        for w, h in [(639, 480), (4097, 480), (640, 479), (640, 2161)]:
            with self.assertRaises(ValueError):
                check(sample(w, h)[0])

    def test_header_and_length(self):
        image, _ = sample()
        raster = image.split(b'\n', 3)[3]
        for header in (b'P3\n640 480\n255\n', b'P6\n640 480\n256\n',
                       b'P6\n0640 480\n255\n', b'P6\n640  480\n255\n',
                       b'P6\n#x\n640 480\n255\n', b'P6\n640 480\n255\n\n'):
            self.assertRaises(ValueError, check, header + raster)
        for bad in (None, b'', image[:-1], image + b'\0'):
            self.assertRaises(ValueError, check, bad)

    def test_blank_and_channels(self):
        self.assertRaises(ValueError, check, b'P6\n640 480\n255\n' + bytes(640*480*3))
        self.assertRaises(ValueError, check, sample(bgr=True)[0])

    def test_single_byte(self):
        image, _ = sample()
        for x, y, channel in [(32, 32, 0), (55, 45, 1), (95, 63, 2)]:
            changed = bytearray(image)
            changed[len(image) - 640*480*3 + (640*y+x)*3 + channel] ^= 1
            self.assertRaises(ValueError, check, bytes(changed))
