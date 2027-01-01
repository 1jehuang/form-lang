"""Check the production isolated process, including raw surface publication."""
from collections import namedtuple
from struct import pack, unpack_from
import subprocess
import unittest

if __package__:
    from .test_browser import BROWSER
else:
    from test_browser import BROWSER


DEFER = 1 << 31
HEADER = 4652
Reply = namedtuple('Reply', 'kind top bottom nodes draws pixels')
PAGE = (b'<style>body{margin:0;background:#193c55}'
        b'div{height:60px;width:113px;background:#1e522c}</style>'
        b'<body><div></div>')


def command(op, a=0, b=0, data=b''):
    return pack('<4I', op, a, b, len(data)) + data


def opening(defer, data=PAGE):
    return command(DEFER if defer else 0, 200, 96, data) + bytes(4096)


class FrameTest(unittest.TestCase):
    def render(self, stream, fail=False):
        p = subprocess.run([BROWSER, '--renderer'], input=stream, capture_output=True, timeout=10)
        self.assertEqual((p.returncode, p.stderr), (int(fail), b''))
        responses = []
        stream = memoryview(p.stdout)
        while stream:
            self.assertGreaterEqual(len(stream), HEADER)
            kind, top, bottom, _, _, nodes, draws, count, *_ = unpack_from('<11I', stream)
            self.assertGreaterEqual(len(stream), HEADER + count)
            responses.append(Reply(kind, top, bottom, nodes, draws, bytes(stream[HEADER:HEADER + count])))
            stream = stream[HEADER + count:]
        return responses

    def check_surface(self, frame, state, capture, expected):
        self.assertEqual(frame.kind, 0)
        self.assertEqual(frame.pixels, expected)
        self.assertEqual(state, frame._replace(kind=7, pixels=b''))
        self.assertEqual(capture.kind, 0)
        self.assertEqual(capture.pixels, expected)

    def test_commit_exact_surface_or_state(self):
        def expected(width, height):
            background = bytes.fromhex('553c1900')
            box = bytes.fromhex('2c521e00')
            return ((box * 113 + background * (width - 113)) * 60 +
                    background * width * (height - 60))
        change = command(1, 163, 100)
        capture = command(21)
        frames = self.render(opening(False) + change)
        later = self.render(opening(True) + capture + change + capture + capture)
        self.assertEqual(len(later), 5)
        self.assertEqual(len(frames), 2)
        for i, view in enumerate([(200, 96), (163, 100)]):
            self.assertGreater(frames[i].draws, 0)
            self.check_surface(frames[i], later[2 * i], later[2 * i + 1], expected(*view))
        self.assertEqual(later[-1], later[-2])

    def test_scroll_clears_and_repaints_every_row(self):
        # The gap is exactly one viewport. At top 27 both retained boxes
        # are offscreen. One row of a different box shows on either side.
        page = (b'<style>body{margin:0}div{height:27px;width:113px;background:#1e522c}'
                b'section{height:96px}#b{width:37px;background:#a61559}</style>'
                b'<body><div></div><section></section><div id=b></div>')
        white = bytes.fromhex('ffffff00')
        first = bytes.fromhex('2c521e00') * 113 + white * (200 - 113)
        last = bytes.fromhex('5915a600') * 37 + white * (200 - 37)
        rows = [first] * 27 + [white * 200] * 96 + [last] * 27

        # Visit every top, jump back into the gap, overscroll, then reset.
        max_top = len(rows) - 96
        positions = [*range(max_top + 1), 27, len(rows), 0]
        moves = [command(2, y) for y in positions[1:]]
        frames = self.render(opening(False, page) + b''.join(moves))
        later = self.render(b''.join(op + command(21) for op in [opening(True, page), *moves]))
        self.assertEqual(len(frames), len(positions))
        self.assertEqual(len(later), 2 * len(positions))
        for i, y in enumerate(positions):
            with self.subTest(step=i, requested=y):
                top = min(y, max_top)
                expected = b''.join(rows[top:top + 96])
                frame = frames[i]
                self.assertEqual((frame.top, frame.bottom, frame.draws), (top, len(rows), 2))
                self.check_surface(frame, later[2 * i], later[2 * i + 1], expected)

    def test_reject_before_content_or_surface(self):
        for raw in [command(21), command(2), command(0, 159, 96), command(0, 160, 95),
                    command(0, 4097, 96), command(0, 160, 3073), pack('<4I', 0, 160, 96, 1048577),
                    command(0, 160, 96) + bytes(4095) + b'x']:
            with self.subTest(header=raw[:16]):
                self.assertEqual(self.render(raw, True), [Reply(1, 0, 0, 0, 0, b'')])
        for op in (0, 13, 28, DEFER | 1):
            self.assertEqual([r.kind for r in self.render(opening(True) + command(op), True)], [7, 1])
        for op in (20, 21, 22, 23, 24, 25):
            self.assertEqual([r.kind for r in self.render(opening(False) + command(op), True)], [0, 1])

    def test_bounded_fetches_and_resume(self):
        data = b'<img src="one.png"><link rel="stylesheet" href="two.css">' * 14
        responses = self.render(opening(True, data) + bytes(4 * 23))
        self.assertEqual([r.kind for r in responses], [3, 2] * 11 + [3, 7])
        self.assertTrue(all(not r.pixels for r in responses))
        bad = self.render(opening(True, data) + pack('<I', 2097153), True)
        self.assertEqual([r.kind for r in bad], [3, 1])


if __name__ == '__main__':
    unittest.main()
