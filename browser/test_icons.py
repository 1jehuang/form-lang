"""Offline external icon checks using the normal sandboxed browser."""
import unittest

if __package__:
    from . import test_browser
else:
    import test_browser


ICON = ('<svg xmlns="http://www.w3.org/2000/svg" role="img" fill="#1973ca" '
        'viewBox="0 0 24 16"><title>Window</title>'
        '<path d="M1 1 23 1V15H1Zm5 3v8h12V4Z"/></svg>')


class IconTest(unittest.TestCase):
    setUp = test_browser.BrowserTest.setUp
    browse = test_browser.BrowserTest.browse
    frame = test_browser.BrowserTest.frame

    def test_local_image_gate(self):
        (self.site / 'window.svgz').write_text(ICON)
        self.start.write_text('<img src="window.svgz" alt="unsupported">')
        self.assertEqual(test_browser.visible(self.browse()), 'unsupported')
        self.start = self.site / 'document.svg'
        self.start.write_text(ICON)
        self.browse(error='Unsupported local file type')

    def test_path_pixels_and_hole(self):
        (self.site / 'window.SVG').write_text(ICON)
        (self.site / 'curve.svg').write_text(
            '<svg viewBox="0 0 16 16"><path fill="#ed6023" '
            'd="M2 8a6 6 0 016-6c3.3137 0 6 2.6863 6 6H2Z"/></svg>')
        self.start.write_text('<body style="background:#ecabcd">'
                              '<img src="window.SVG"><img src="curve.svg">')
        page, image = self.frame()
        (x, y, w, h), (a, b, u, v) = [n['box'] for n in page['nodes'] if n['tag'] == 'img']
        self.assertEqual((w, h, u, v), (24, 16, 16, 16))
        self.assertEqual(image.getpixel((x + 2, y + 2)), (25, 115, 202))
        self.assertEqual(image.getpixel((x + 12, y + 8)), (236, 171, 205))
        self.assertEqual(image.getpixel((a + 8, b + 4)), (237, 96, 35))
        self.assertEqual(image.getpixel((a + 8, b + 12)), (236, 171, 205))
        colors = image.crop((a, b, a + u, b + v)).getcolors()
        self.assertGreater(len(colors), 2)  # Antialiased coverage.

    def test_quarter_arc_circle(self):
        (self.site / 'disk.svg').write_text(
            '<svg viewBox="0 0 80 80"><path d="M40 6 A34 34 0 0 1 74 40 '
            '34 34 0 0 1 40 74 34 34 0 0 1 6 40 34 34 0 0 1 40 6Z"/></svg>')
        self.start.write_text('<img src="disk.svg">')
        page, image = self.frame()
        (x, y, w, h), = [d['box'] for d in page['draws'] if d['kind'] == 3]
        self.assertEqual((w, h), (80, 80))
        covered = 0
        for j in range(h):
            for i in range(w):
                r2 = (i + 0.5 - 40)**2 + (j + 0.5 - 40)**2
                ink = 255 - image.getpixel((x+i, y+j))[0]
                if r2 < 33**2:
                    self.assertEqual(ink, 255, (i, j))
                elif r2 > 35**2:
                    self.assertEqual(ink, 0, (i, j))
                covered += ink
        self.assertAlmostEqual(covered / 255, 3.14159 * 34**2, delta=8)

    def test_rejected_icons_use_alt(self):
        def path(d):
            return f'<svg viewBox="0 0 24 24"><path d="{d}"/></svg>'

        rejected = [
            '<!DOCTYPE svg>' + ICON, ICON.replace('Window', '&entity;'),
            ICON.replace('Window', '<script/>'), ICON.replace('Window', '\x00'),
            ICON.replace('<path', '<text>X</text><path'), ICON + '<script/>',
            ICON.replace('<path', '<path href="/other.svg"'),
            ICON.replace('<svg', '<svg onload="run()"'),
            ICON.replace('#1973ca', 'url(#gradient)'),
            ICON.replace('24 16', '129 16'), ICON + ' ' * 8192,
            path('M0 0L1'), path('L2 3Z'), path('M0 0H9999Z'),
            path('M0 0a1 1 0 01 4 4'), path('M0 0' + 'h0' * 1024),
            path('M0 0' * 65), path('M0 0' + 'H128H0' * 17),
        ]
        names = [f'bad{i}' for i in range(len(rejected))]
        for name, content in zip(names, rejected):
            (self.site / (name + '.svg')).write_text(content)
        self.start.write_text(''.join(f'<img src="{n}.svg" alt="{n}">' for n in names))
        page = self.browse()
        self.assertEqual([d['text'] for d in page['draws'] if d['text']], names)


if __name__ == '__main__':
    unittest.main()
