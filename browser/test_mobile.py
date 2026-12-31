"""End-to-end mobile sessions against the sealed binary, no network required."""
from io import BytesIO
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import unittest

from PIL import Image

if __package__:
    from .test_browser import BROWSER, click
else:
    from test_browser import BROWSER, click


def read_frame(stream):
    header = stream.read(48)
    if len(header) != 48:
        raise ValueError('Truncated browser header')
    magic, flags, w, h, top, bottom, first, rows, a, b, c, n = struct.unpack('!4s11I', header)
    if magic != b'FMB1' or flags > 15 or not 0 < a < 4096 or max(b, c) > 255 or n > 16 << 20:
        raise ValueError('Invalid browser header')
    if first != max(0, top - h) or first + rows != min(max(bottom, h), top + 2 * h):
        raise ValueError('Invalid browser strip')
    url, title, status = [stream.read(i).decode() for i in (a, b, c)]
    with Image.open(BytesIO(stream.read(n))) as image:
        if image.size != (w, rows) or image.mode != 'RGBA':
            raise ValueError('Wrong raster')
        pixels = image.copy()
    return dict(flags=flags, top=top, bottom=bottom, h=h, url=url, title=title, first=first,
                pixels=pixels, status=status)


class MobileTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)

    def run_stream(self, *events, binary=BROWSER, reject=False):
        data = b''.join(e if isinstance(e, bytes) else (e + '\n').encode() for e in events)
        result = subprocess.run([binary, '--mobile'], input=data, capture_output=True, timeout=12)
        self.assertEqual(result.returncode, int(reject), result.stderr)
        self.assertFalse(result.stderr)
        stream = BytesIO(result.stdout)
        frames = [read_frame(stream) for _ in range(len(events) - int(reject))]
        self.assertFalse(stream.read())
        return frames

    def cli(self, *actions, size='360x300'):
        png = self.work / 'reference.png'
        args = [BROWSER, '--size', size, '--dump', '--snapshot', png]
        for action in actions:
            args.extend(['--action', action])
        doc = json.loads(subprocess.check_output(args, timeout=5))
        with Image.open(png) as im:
            return doc, im.convert('RGBA')

    def test_same_pixels_including_local_prefetch_and_reflow(self):
        doc, initial = self.cli()
        limit = doc['bottom'] - 300
        self.assertGreater(limit, 300)
        frames = self.run_stream('start:360x300', '130 scroll', f'{limit} scroll',
                                 '0 resize:511x365', '0 resize:360x300')
        for frame in frames[:3]:
            self.assertEqual((frame['title'], frame['url'], frame['flags']), ('Start', '/index.html', 0))
            sheet = frame['pixels']
            for top in (frame['first'], frame['top'], frame['first'] + sheet.height - 300):
                offset = top - frame['first']
                _, expected = self.cli('scroll:' + str(top))
                self.assertEqual(sheet.crop((0, offset, 360, offset + 300)).tobytes(), expected.tobytes())
        self.assertEqual(frames[3]['pixels'].crop((0, 0, 511, 365)).tobytes(),
                         self.cli(size='511x365')[1].tobytes())
        self.assertEqual(frames[4]['pixels'].crop((0, 0, 360, 300)).tobytes(), initial.tobytes())

    def test_prefetched_tap_history_find_and_preserved_failure(self):
        doc, _ = self.cli()
        link = next(d for d in doc['draws'] if d['text'] == 'How a page becomes pixels')
        frames = self.run_stream('start:360x300', '240 ' + click(link, 240), '0 find:page',
                                 '0 back', '240 open:https://127.0.0.1/', '240 forward', '0 reload')
        self.assertEqual(frames[1]['url'], '/guide.html')
        self.assertEqual(frames[1]['flags'], 1)
        self.assertIn(' of ', frames[2]['status'])
        self.assertEqual((frames[3]['top'], frames[3]['flags']), (240, 2))
        self.assertEqual(frames[4]['flags'], 2 | 8)
        self.assertEqual(frames[4]['pixels'].tobytes(), frames[3]['pixels'].tobytes())
        self.assertEqual([f['url'] for f in frames[5:]], ['/guide.html', '/guide.html'])

    def test_phone_input_is_not_replayed(self):
        doc, _ = self.cli(size='390x700')
        card = next(d for d in doc['draws'] if d['text'] == 'Make a sighting card')
        doc, _ = self.cli(click(card), size='390x700')
        field = next(n for n in doc['nodes'] if n['tag'] == 'input')
        frames = self.run_stream('start:390x700', '0 ' + click(card), '0 ' + click(field),
                                 '0 replace:Red Kite', '0 enter', '0 back')
        self.assertEqual(frames[2]['flags'], 1 | 4)
        self.assertEqual(frames[4]['url'], '/card.html?bird=Red+Kite&habitat=Garden')
        self.assertEqual(frames[5]['pixels'].tobytes(), frames[1]['pixels'].tobytes())

    def test_protocol_bounds_and_no_extra_files(self):
        for bad in ['start:1025x300', 'start:360x1281', 'start:160x95', 'start:360x300 /index.html',
                    b'start:360x300', b'start:360x300\x00\n', b'X' * 4200]:
            self.run_stream(bad, reject=True)
        for bad in ['0 dump', '0 click:360,0', '0 click:0,300', '0 replace:secret', '0 open:/private.html',
                    '0 open:file:///tmp/page', '0 open:http://example.org/', '0 resize:1111x300',
                    '0 find:' + 'a' * 129, '0 enter', '0 start:360x300', '99999999999 scroll']:
            self.run_stream('start:360x300', bad, reject=True)
        binary = self.work / 'form-browser'
        shutil.copy2(BROWSER, binary)
        pages = self.work / 'pages'
        pages.mkdir()
        (pages / 'index.html').write_text('<a style="display:block" href="extra.html">Extra</a>')
        (pages / 'extra.html').write_text('<title>Not part of the bundle</title>')
        _, frame = self.run_stream('start:360x300', '0 click:15,15', binary=binary)
        self.assertEqual((frame['flags'], frame['url']), (8, '/index.html'))
        self.assertIn('Not a bundled page', frame['status'])
        self.assertEqual(subprocess.run([binary, '--mobile', pages / 'extra.html'],
                                        capture_output=True).returncode, 2)
