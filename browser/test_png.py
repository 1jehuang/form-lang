"""Independent scanline generator, sealed native codecs and actual browser snapshots."""
import ctypes as c
from io import BytesIO
import json
import os
from pathlib import Path
from random import Random
from struct import pack, unpack_from
import subprocess
import tempfile
import unittest
import zlib

from PIL import Image

if __package__:
    from . import build
    from .test_browser import BROWSER
else:
    import build
    from test_browser import BROWSER


MAGIC = b'\x89PNG\r\n\x1a\n'
ADAM = [(0, 0, 8, 8), (4, 0, 8, 8), (0, 4, 4, 8), (2, 0, 4, 4),
        (0, 2, 2, 4), (1, 0, 2, 2), (0, 1, 1, 2)]
DEPTHS = {0: (1, 2, 4, 8, 16), 2: (8, 16), 3: (1, 2, 4, 8), 4: (8, 16), 6: (8, 16)}


def chunk(tag, data=b''):
    return pack('>I', len(data)) + tag + data + pack('>I', zlib.crc32(tag + data))


def header(w, h, mode=2, bits=8, interlace=0):
    return MAGIC + chunk(b'IHDR', pack('>IIBBBBB', w, h, bits, mode, 0, 0, interlace))


def filtered(row, prior, step, f):
    result = bytearray([f])
    for i, sample in enumerate(row):
        left = row[i-step] if i >= step else 0
        above = prior[i]
        corner = prior[i-step] if i >= step else 0
        target = left + above - corner
        paeth = min((left, above, corner), key=lambda v: abs(v - target))
        predictor = (0, left, above, (left + above)//2, paeth)[f]
        result.append((sample - predictor) % 256)
    return bytes(result)


def fixture(w, h, mode, bits, interlace):
    """Construct samples first, not by decoding the input being tested."""
    rng = Random(mode * 256 + bits)
    channels = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}[mode]
    n = 1 << bits
    pixels = [tuple(rng.randrange(n) for _ in range(channels)) for _ in range(w*h)]
    key = pixels[0]
    data = header(w, h, mode, bits, interlace)
    if bits == 16:
        data += chunk(b'sRGB', b'\0')
    if mode == 3:
        palette = [rng.randbytes(3) for _ in range(n)]
        alphas = rng.randbytes(n-1)
        data += chunk(b'PLTE', b''.join(palette)) + chunk(b'tRNS', alphas)
    if mode in (0, 2):
        data += chunk(b'tRNS', pack('>' + 'H'*channels, *key))
    expected = bytearray()
    for pixel in pixels:
        parts = [round(255*v/(n-1)) for v in pixel]
        if mode == 3:
            i, = pixel
            expected.extend(palette[i][::-1])
            expected.append((alphas + b'\xff')[i])
        else:
            expected.extend(parts[:1]*3 if mode in (0, 4) else parts[2::-1])
            expected.append(parts[-1] if mode >= 4 else (0 if pixel == key else 255))
    raw = bytearray()
    for x0, y0, dx, dy in ADAM if interlace else [(0, 0, 1, 1)]:
        if x0 >= w:
            continue
        prior = None
        for y in range(y0, h, dy):
            string = ''.join(f'{v:0{bits}b}' for x in range(x0, w, dx) for v in pixels[y*w+x])
            string += '0' * (-len(string) % 8)
            row = int(string, 2).to_bytes(len(string)//8, 'big')
            raw.extend(filtered(row, prior or bytes(len(row)), max(1, bits*channels//8), y % 5))
            prior = row
    coded = zlib.compress(raw)
    data += b''.join(chunk(b'IDAT', part) for part in (coded[:1], b'', coded[1:9], coded[9:]))
    return data + chunk(b'IEND'), expected


class PngTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name)
        # Same checked set as the application, no C adapter, no runtime libraries.
        sources = build.assemble(cls.work)
        path = cls.work / 'engine.so'
        subprocess.run(['cc', '-nostdlib', '-shared', '-Wl,-Bsymbolic,-z,noexecstack,--no-undefined',
                        *sources, '-o', path], check=True, env=dict(os.environ, TMPDIR=str(cls.work)))
        cls.lib = c.CDLL(str(path))
        for name, arity in [('brPng', 6), ('brPngBound', 2), ('brReadPng', 5),
                            ('brInflate', 5), ('brPngWork', 3), ('brPngBytes', 3)]:
            fn = getattr(cls.lib, name)
            fn.argtypes = [c.c_uint64] * arity
            fn.restype = c.c_uint64

    def region(self, n):
        buf = c.create_string_buffer(b'\xa5'*(n+34), n+34)
        def check():
            self.assertEqual(buf[:17] + buf[-17:], b'\xa5'*34)
        return buf, c.addressof(buf)+17, check

    def decode(self, data, capacity, valid=True):
        src = c.create_string_buffer(data)
        n = self.lib.brPngWork(len(data), capacity, data[24] if len(data) > 24 else 8)
        work, scratch, check = self.region(n)
        out, dst, guard = self.region(24+capacity)
        status = self.lib.brReadPng(c.addressof(src), len(data), dst, capacity, scratch)
        self.assertEqual(status, int(valid))
        check()
        guard()
        self.assertEqual(src.raw[:-1], data)
        if not valid:
            self.assertEqual(out[17:41], b'\xa5'*24)
            return
        w, h = unpack_from('>II', data, 16)
        self.assertEqual(unpack_from('<QQQ', out, 17), (dst+24, w, h))
        self.assertEqual(self.lib.brPngBytes(c.addressof(src), len(data), capacity), w*h*4)
        return out[41:41+w*h*4]

    def test_modes_passes_packing_and_filters(self):
        for mode, depths in DEPTHS.items():
            for depth in depths:
                for interlace in (0, 1):
                    for w, h in ((1, 1), (3, 2), (19, 31)):
                        with self.subTest(mode=mode, bits=depth, adam=interlace, w=w):
                            data, pixels = fixture(w, h, mode, depth, interlace)
                            self.assertEqual(self.decode(data, len(pixels)), pixels)
                            self.decode(data, len(pixels)-1, False)

    def test_gamma_and_alpha(self):
        for gamma in (45455, 70000, 100000, 200000):
            raw = b'\0' + b''.join(bytes([i, i]) for i in range(256))
            data = (header(256, 1, 4) + chunk(b'gAMA', pack('>I', gamma)) +
                    chunk(b'IDAT', zlib.compress(raw)) + chunk(b'IEND'))
            got = self.decode(data, 1024)
            for i, (v, a) in enumerate(zip(got[::4], got[3::4])):
                self.assertEqual(a, i)
                self.assertAlmostEqual(v, round(255*(i/255)**(100000/(2.2*gamma))), delta=1)

    def test_corrupt_or_incomplete(self):
        good, _ = fixture(3, 2, 3, 4, 1)
        for i in range(len(good)):
            self.decode(good[:i], 24, False)
            self.decode(good[:i] + bytes([good[i] ^ 1]) + good[i+1:], 24, False)
        z = zlib.compress(b'\0abc')
        data = chunk(b'IDAT', z)
        for mid in (chunk(b'IDAT', z[:-1]+b'\0'), chunk(b'IDAT', zlib.compress(b'\5abc')),
                    data+data, chunk(b'IHDR')+data, chunk(b'ABCD')+data, data+chunk(b'PLTE', b'xyz'),
                    chunk(b'IDAT', z[:2])+chunk(b'tEXt', b'k\0v')+chunk(b'IDAT', z[2:])):
            self.decode(header(1, 1) + mid + chunk(b'IEND'), 4, False)
        for w, h in [(0,1), (1,0), (4097,1), (1,4097), (4096,2049)]:
            src = c.create_string_buffer(header(w, h))
            self.assertFalse(self.lib.brPngBytes(c.addressof(src), 33, 1<<30))

    def test_exact_inflate_and_declared_window(self):
        raw = Random(9).randbytes(4000)*3 + bytes(8900)
        for level, strategy in [(0, 0), (3, zlib.Z_FIXED), (9, 0), (7, zlib.Z_HUFFMAN_ONLY)]:
            enc = zlib.compressobj(level, strategy=strategy)
            data = enc.compress(raw) + enc.flush()
            for src, n, ok in [(data, len(raw), True), (data, len(raw)-1, False),
                               (data, len(raw)+1, False), (data[:-1], len(raw), False),
                               (data[:-4] + b'\0' + data[-4:], len(raw), False),
                               (data[:-1]+bytes([data[-1]^1]), len(raw), False)]:
                buf = c.create_string_buffer(src)
                dst, p, guard = self.region(n)
                work, q, check = self.region(4096)
                self.assertEqual(self.lib.brInflate(c.addressof(buf), len(src), p, n, q), int(ok))
                if ok:
                    self.assertEqual(dst[17:-17], raw)
                check()
                guard()
        # Valid header check bits but a 256-byte window cannot copy 4000 bytes back.
        buf = c.create_string_buffer(b'\x08\x1d' + zlib.compress(raw)[2:])
        self.assertFalse(self.lib.brInflate(c.addressof(buf), len(buf)-1, p, n, q))

    def test_output_capacity_and_xrgb(self):
        for w, h in [(1,1), (64,3), (65,2), (66,2), (4096,4), (119,157)]:
            for src in (Random(w).randbytes(4*w*h), b'\x80\0\x09\x01'*(w*h)):
                buf = c.create_string_buffer(src)
                cap = self.lib.brPngBound(w, h)
                self.assertEqual(cap, (684+9*h+29*w*h+6*w+7)//8+20)
                out, p, guard = self.region(cap)
                work, q, check = self.region(36864)
                n = self.lib.brPng(c.addressof(buf), w, h, p, cap, q)
                self.assertTrue(0 < n <= cap)
                with Image.open(BytesIO(out[17:17+n])) as im:
                    self.assertEqual(im.tobytes(), Image.frombytes('RGB', (w,h), src, 'raw', 'BGRX').convert('RGBA').tobytes())
                guard()
                short, p, guard = self.region(n-1)
                self.assertFalse(self.lib.brPng(c.addressof(buf), w, h, p, n-1, q))
                check()
                guard()
                self.assertEqual(buf.raw[:-1], src)
        self.assertLessEqual(self.lib.brPngBound(1024, 3840), 16<<20)
        for dims in [(0,1), (1,0), (1,4097), (4097,1), (4096,3073)]:
            self.assertFalse(self.lib.brPngBound(*dims))

    def test_production_png(self):
        page = self.work/'index.html'
        page.write_text('<body style="margin:0;line-height:16px"><img src="pic.png" alt="error">')
        image = self.work/'pic.png'
        frame = self.work/'frame.png'
        data, pixels = fixture(23, 16, 2, 16, 1)
        image.write_bytes(data)
        cmd = [BROWSER, page, '--size', '160x96', '--snapshot', frame, '--dump']
        doc = json.loads(subprocess.check_output(cmd))
        self.assertEqual(next(n['box'] for n in doc['nodes'] if n['tag']=='img'), [0,0,23,16])
        with Image.open(frame) as im:
            expected = Image.new('RGBA', (160,96), 'white')
            photo = Image.frombytes('RGBA', (23,16), bytes(pixels), 'raw', 'BGRA')
            expected.alpha_composite(photo)
            self.assertEqual(im.tobytes(), expected.tobytes())
        image.write_bytes(data[:-1])
        doc = json.loads(subprocess.check_output(cmd))
        self.assertIn('error', [d['text'] for d in doc['draws']])
        self.assertNotIn(b'libpng', subprocess.check_output(['readelf', '-d', BROWSER]))


if __name__ == '__main__':
    unittest.main()
