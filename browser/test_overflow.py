"""Native checks for overflow, nonshrinking galleries and their hit rectangles."""
import unittest

from PIL import Image, ImageChops

if __package__:
    from . import test_browser
else:
    import test_browser


def by_id(page):
    return {n['id']: n for n in page['nodes'] if n['id']}


class OverflowTest(unittest.TestCase):
    setUp = test_browser.BrowserTest.setUp
    browse = test_browser.BrowserTest.browse
    frame = test_browser.BrowserTest.frame

    def test_no_wrap_scroll_preserves_peer_and_full_text(self):
        text = 'A string of exact UTF-8 text, with café in the middle and a tail.'
        style = '''<style>* {box-sizing:border-box} div {display:flex;gap:10px;width:250px}
            pre {white-space:nowrap;overflow-x:auto;font:14.4px monospace;line-height:36px;
                 margin:0;padding:0;min-width:180px;background:#fff;color:#111}
            button {width:60px;margin:0;padding:0;background:#abcdef;border:0}
            </style>'''
        self.start.write_text(style + f'<div><pre id=command>{text}</pre>'
                              '<button id=action>next</button></div>')
        before, first = self.frame()
        nodes = by_id(before)
        self.assertEqual(nodes['command']['box'], [0, 0, 180, 36])
        self.assertEqual(nodes['action']['box'], [190, 0, 60, 36])
        self.assertGreater(nodes['command']['reach'], 128)
        after, second = self.frame('pan-right:18,10')
        self.assertEqual(by_id(after)['command']['pan'], 64)
        self.assertEqual(by_id(after)['action'], nodes['action'])
        self.assertEqual(next(d['box'] for d in after['draws'] if d['text'] == text),
                         [0, 0, 180, 36])
        selected = self.browse('pan-right:18,10', 'select-all')
        self.assertEqual(selected['selection'], text)
        self.assertEqual(self.frame('pan-right:18,10', 'pan-left:18,10')[1].tobytes(),
                         first.tobytes())
        self.assertEqual(self.frame('pan-right:201,10')[1].tobytes(), first.tobytes())
        self.assertEqual(first.crop((180, 0, 250, 36)).tobytes(),
                         second.crop((180, 0, 250, 36)).tobytes())
        # Use the entire run painted without clipping as the oracle. Panning
        # cuts through the interior of a glyph, not just a UTF-8 boundary.
        self.start.write_text(style + f'<pre style="overflow:visible">{text}</pre>')
        _, full = self.frame()
        for offset, image in [(0, first), (64, second)]:
            oracle = full.crop((offset, 0, offset+180, 36))
            self.assertIsNone(ImageChops.difference(image.crop((0, 0, 180, 36)), oracle).getbbox())

    def test_shrink_respects_minimum_and_cascade(self):
        for declaration, fits in [('min-width:80px', True), ('min-width:81px', False),
                                  ('flex-shrink:0', False), ('flex:none', False),
                                  ('flex:none;flex-shrink:1', True), ('flex:0 0 auto', False),
                                  ('overflow:visible', False)]:
            with self.subTest(declaration=declaration):
                self.start.write_text(f'''<div style="display:flex;width:140px;gap:8px">
                    <div id=left style="overflow-x:auto;width:138px;height:24px;{declaration}"></div>
                    <button id=right style="box-sizing:border-box;width:52px">x</button></div>''')
                nodes = by_id(self.browse())
                self.assertEqual(nodes['left']['box'][2], 80 if fits else 138)
                self.assertEqual(nodes['right']['box'][:2], [88, 0] if fits else [0, 24])

    def test_responsive_sizes_on_resize_and_invalid_arms(self):
        self.start.write_text('''<style>
            section {width:80%;display:flex;overflow-x:auto;gap:8px}
            div {flex:0 0 min(75%, 220px); height:clamp(50px, 20vw, 110px)}
            #b {flex-basis:min(220px, 75%)} #c {height:clamp(70px, 30vw, 35px)}
            #d {height:26px;height:clamp(20px, 35vw, 100px, 0px);flex-basis:min(1em, 40px)}
            </style><section id=row><div id=a></div><div id=b></div>
            <div id=c></div><div id=d></div></section>''')
        for size in (160, 257, 311, 399, 600, 1100):
            with self.subTest(width=size):
                nodes = by_id(self.browse(f'resize:{size}x310'))
                container = size * 80 // 100
                width = min((container * 75 + 50) // 100, 220)
                height = max(50, min((size * 20 + 50) // 100, 110))
                self.assertEqual(nodes['a']['box'], [0, 0, width, height])
                self.assertEqual(nodes['b']['box'], [width + 8, 0, width, height])
                self.assertEqual(nodes['c']['box'][2:], [width, 70])
                self.assertEqual(nodes['d']['box'][2:], [width, 26])
                self.assertEqual(nodes['row']['reach'], 4 * width + 24 - container)
                moved = self.browse(f'resize:{size}x310', 'pan-right:20,4')
                self.assertEqual(by_id(moved)['row']['pan'], min(64, nodes['row']['reach']))

    def test_clipped_bitmap_sampling_tab_reveal_and_hit(self):
        # Every column has a distinct color, so rescaling a clipped crop or
        # sampling the wrong source fraction cannot match the expected image.
        strip = Image.new('RGB', (120, 32))
        for x in range(120):
            strip.paste((x, 100, 255-x), (x, 0, x+1, 32))
        strip.save(self.site / 'pattern.png')
        self.start.write_text('''<style>nav {display:flex;overflow:auto;width:172px;gap:8px}
            a {flex:0 0 120px} img {height:32px;width:100%}</style>
            <nav id=row><a id=a href="#a"><img src="pattern.png"></a>
            <a id=b href="#b"><img src="pattern.png"></a></nav>''')
        for actions, pan in [((), 0), (('pan-right:16,4',), 64), (('pan-right:16,4',)*2, 76)]:
            with self.subTest(pan=pan):
                page, frame = self.frame(*actions)
                row = by_id(page)['row']
                self.assertEqual((row['pan'], row['reach']), (pan, 76))
                oracle = Image.new('RGB', (248, 32), 'white')
                oracle.paste(strip, (0, 0))
                oracle.paste(strip, (128, 0))
                actual = frame.crop((0, 0, 172, 32))
                self.assertIsNone(ImageChops.difference(actual, oracle.crop((pan, 0, pan+172, 32))).getbbox())
                self.assertEqual(frame.getpixel((172, 8)), (255, 255, 255))
                self.assertTrue(self.browse(*actions, f'click:{128-pan},5')['url'].endswith('#b'))
                self.assertFalse(self.browse(*actions, 'click:172,5')['url'].endswith('#b'))
        self.assertEqual(by_id(self.browse('tab', 'tab'))['row']['pan'], 76)
        self.assertEqual(by_id(self.browse('tab', 'tab', 'shift-tab'))['row']['pan'], 0)

    def test_pan_crops_original_borders_and_corners(self):
        # A clipped side is not a new border. Compare against the same
        # uncropped cards, including a sliver narrower than two radii.
        for style in ('border:3px solid #a13', 'border-radius:18px;background:#183',
                      'border:5px solid #a13;border-radius:18px;background:#183'):
            with self.subTest(style=style):
                html = ('''<style>section {display:flex;gap:8px;background:#eee;margin-left:7px}
                    div {box-sizing:border-box;flex:0 0 120px;height:48px;''' + style + '''}
                    </style><section id=row style="width:248px;overflow-x:auto">
                    <div></div><div></div></section>''')
                self.start.write_text(html)
                _, full = self.frame()
                for width in (130, 172):
                    self.start.write_text(html.replace('width:248px', f'width:{width}px'))
                    for steps in (0, 1, 2):
                        offset = min(64 * steps, 248 - width)
                        page, frame = self.frame(*(['pan-right:14,15'] * steps))
                        self.assertEqual(by_id(page)['row']['pan'], offset)
                        expected = Image.new('RGB', (640, 48), 'white')
                        expected.paste(full.crop((7 + offset, 0, 7 + offset + width, 48)), (7, 0))
                        actual = frame.crop((0, 0, 640, 48))
                        self.assertIsNone(ImageChops.difference(actual, expected).getbbox(),
                                          (width, offset))

    def test_contain_both_axes_and_flex(self):
        for size, ink in [((5, 10), [15, 0, 10, 20]), ((5, 1), [0, 6, 40, 8]),
                          ((8, 4), [0, 0, 40, 20]), ((2, 3), [13, 0, 13, 20])]:
            for mode in ('block', 'flex'):
                with self.subTest(size=size, mode=mode):
                    Image.new('RGB', size, '#2277cc').save(self.site / 'image.png')
                    self.start.write_text(f'''<div style="display:{mode};background:#080808">
                        <img id=tile src="image.png" style="object-fit:contain;width:40px;height:20px"></div>''')
                    page, frame = self.frame()
                    self.assertEqual(by_id(page)['tile']['box'], [0, 0, 40, 20])
                    self.assertEqual([d['box'] for d in page['draws'] if d['kind'] == 3], [ink])
                    oracle = Image.new('RGB', (40, 20), '#080808')
                    x, y, w, h = ink
                    oracle.paste('#2277cc', (x, y, x+w, y+h))
                    self.assertIsNone(ImageChops.difference(oracle, frame.crop((0, 0, 40, 20))).getbbox())


if __name__ == '__main__':
    unittest.main()
