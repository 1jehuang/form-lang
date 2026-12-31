"""Offline comparisons of the native boxes, display list and pixels with small models."""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest

from PIL import Image, ImageChops


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()
HEIGHT = 192
CENTER = '''<!doctype html><html dir="ltr"><head><style>
    html,body { margin:0; padding:0; border:0; background:#fff }
    #box { display:block; width:auto; max-width:320px; height:48px;
           margin:0 auto; padding:0; border:0; background:#19ac73 }
    </style></head><body><div id="box"></div></body></html>'''


def render(root, html, width, *actions):
    page, frame = root / 'index.html', root / 'frame.png'
    page.write_text(html, encoding='utf-8')
    frame.unlink(missing_ok=True)
    cmd = [BROWSER, '--size', f'{width}x{HEIGHT}', page]
    for action in actions:
        cmd.extend(['--action', action])
    dump = subprocess.check_output([*cmd, '--dump', '--snapshot', frame], timeout=15)
    with Image.open(frame) as image:
        return json.loads(dump), image.convert('RGB')


def check_box(page, frame, box, expected):
    index, = (i for i, n in enumerate(page['nodes']) if n['id'] == 'box')
    draw, = (r for r in page['draws'] if r['node'] == index and r['kind'] == 1)
    size = page['width'], page['height']
    if size != expected.size or frame.size != expected.size:
        raise AssertionError(f'viewport: {size}, image: {frame.size}, expected {expected.size}')
    for label, actual in [('layout', page['nodes'][index]['box']), ('draw', draw['box'])]:
        if actual != box:
            raise AssertionError(f'{size} {label}: got {actual}, expected {box}')
    diff = ImageChops.difference(frame, expected).getbbox()
    if diff:
        raise AssertionError(f'{size} pixels differ inside {diff}')


def check_center(width, initial=None):
    w = min(width, 320)
    x = (width - w) // 2
    expected = Image.new('RGB', (width, HEIGHT), 'white')
    expected.paste('#19ac73', (x, 0, x + w, 48))
    actions = [f'resize:{width}x{HEIGHT}'] if initial else []
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        page, frame = render(Path(directory), CENTER, initial or width, *actions)
        check_box(page, frame, [x, 0, w, 48], expected)


class RenderModelTest(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_center_even_odd_and_reflow(self):
        for width in (160, 319, 320, 321, 322, 511, 1024, 4096):
            with self.subTest(width=width):
                check_center(width)
                check_center(width, 240 if width > 320 else 1024)

    def test_responsive_padded_column(self):
        # The website regression: applying a max to content rather than the
        # border box makes a centered column too wide by exactly two insets.
        html = '''<style>* {box-sizing:border-box}
            main {max-width:860px;margin:auto;padding:0 24px;min-height:48px;background:#19ac73}
            @media (max-width:600px) {main {padding:0 16px}}
            </style><main id=box><div id=inside></div></main>'''
        for width in (160, 360, 600, 601, 859, 860, 861, 908, 1024, 1440):
            with self.subTest(width=width):
                w, pad = min(width, 860), 16 if width <= 600 else 24
                x = (width - w) // 2
                expected = Image.new('RGB', (width, HEIGHT), 'white')
                expected.paste('#19ac73', (x, 0, x + w, 48))
                page, frame = render(self.root, html, 740, f'resize:{width}x{HEIGHT}')
                check_box(page, frame, [x, 0, w, 48], expected)
                inside, = (n for n in page['nodes'] if n['id'] == 'inside')
                self.assertEqual(inside['box'], [x + pad, 0, w - 2 * pad, 0])

    def test_box_limits_and_character_measure(self):
        html = '''<style>main{width:300px}
            div{padding:3px 8px;border:2px solid red;min-height:20px;max-width:50%}
            #outer,#floor,#tiny{box-sizing:border-box}
            #floor{min-width:180px;height:30px}
            #tiny{width:2px;min-height:3px}
            article{font-family:monospace;font-size:17px;max-width:12ch}
            </style><main><div id=inner></div><div id=outer></div><div id=floor></div>
            <div id=tiny></div><article id=measure>000000000000</article></main>'''
        page, _ = render(self.root, html, 700)
        boxes = {n['id']: n['box'][2:] for n in page['nodes'] if n['id']}
        self.assertEqual(boxes['inner'], [170, 30])
        self.assertEqual(boxes['outer'], [150, 20])
        self.assertEqual(boxes['floor'], [180, 30])
        self.assertEqual(boxes['tiny'], [20, 10])
        run, = (d for d in page['draws'] if d['text'] == '000000000000')
        self.assertEqual(boxes['measure'][0], run['box'][2])

    def test_fixed_grid_consecutive_edges(self):
        # Liberation Mono's design advance is 600 thousandths of an em.
        # Don't train the oracle on a run measured by the engine itself.
        text = 'abcdefghijklmnopqrst' * 10
        for size, tracking, pitch in [('14.4px', 'normal', 864), ('.95rem', 'normal', 912),
                                      ('2.5rem', '-.02em', 2320), ('90%', '-.4px', 824)]:
            html = f'''<style>div {{font-family:monospace; font-size:{size};
                letter-spacing:{tracking};line-height:48px}}</style><div>{text}</div>'''
            for width in (181, 256, 633, 1933):
                with self.subTest(size=size, width=width):
                    page, _ = render(self.root, html, width)
                    pos = 0
                    runs = [r for r in page['draws'] if r['kind'] == 2]
                    self.assertEqual(''.join(r['text'] for r in runs), text)
                    for i, run in enumerate(runs):
                        first = (pos * pitch + 50) // 100
                        pos += len(run['text'])
                        end = (pos * pitch + 50) // 100
                        self.assertEqual(run['box'], [0, i * 48, end-first, 48])
                        self.assertLessEqual(end-first, width)
                        if pos < len(text):
                            self.assertGreater(((pos+1)*pitch+50)//100 - first, width)
                    self.assertEqual(sum(r['box'][2] for r in runs), (len(text)*pitch+50)//100)

    def test_fractional_mono_spaces_and_ch(self):
        words = 'a b cd efghi jk lmno p q rst u v w x y z'
        html = f'''<style>body{{margin:0;font-family:monospace;font-size:.9rem}}
            main {{display:flex;flex-direction:column;align-items:center}}
            #a {{max-width:60ch}} #b {{font-size:inherit;white-space:nowrap}}
            </style><body><main><div id=a>{'0'*60}</div><div id=b>{words}</div></main></body>'''
        page, _ = render(self.root, html, 900)
        for ident, text in [('a', '0'*60), ('b', words)]:
            node, = (n for n in page['nodes'] if n['id'] == ident)
            run, = (r for r in page['draws'] if r['text'] == text)
            width = (len(text)*864+50)//100
            self.assertEqual(node['box'][2], width)
            self.assertEqual(run['box'], node['box'])
            self.assertEqual(run['box'][0], (900-width)//2)

    def test_responsive_command_and_card_rows(self):
        # Two independent exact-fit boundaries: three cards need 400px, the
        # command and button need 427px. Include both sides after a resize.
        Image.new('RGB', (8, 4), '#19ac73').save(self.root / 'card.webp', lossless=True)
        text = '0123456789 ' * 3 + 'ABCDEFGHI'
        cards = ''.join(f'<a id={k} href="#{k}"><img src="card.webp"></a>' for k in 'abc')
        html = '''<!doctype html><html><head><style>
            @layer base { :where(section,nav,main) {display:flex} }
            * {box-sizing:border-box} :root {--pad:24px;--paper:#123456}
            @media (max-width:480px) { :root {--pad:16px} }
            body {margin:0} main {max-width:576px;margin:auto;padding:0 var(--pad);
                flex-direction:column;align-items:center;gap:8px}
            section {max-width:100%} pre {margin:0;padding:0;font:14.4px monospace;
                line-height:32px;white-space:nowrap;overflow-x:auto}
            button {width:64px;height:32px;margin:0;padding:0;border:0;flex:none}
            nav {flex-wrap:wrap;gap:8px;width:100%;justify-content:center}
            a {width:128px;height:32px;background:var(--paper)}
            img {width:128px;height:32px;object-fit:contain}
            </style></head><body><main><section><pre id=command>''' + text + '''</pre>
            <button id=go>go</button></section><nav id=cards>''' + cards + '</nav></main></body></html>'
        run = (len(text) * 864 + 50) // 100
        for width in (360, 431, 432, 458, 459, 480, 481, 761):
            with self.subTest(width=width):
                outer, pad = min(width, 576), 16 if width <= 480 else 24
                left, room = (width - outer) // 2 + pad, outer - 2 * pad
                visible = min(run, room - 64)
                x = left + (room - visible - 64) // 2
                page, frame = render(self.root, html, 840, f'resize:{width}x{HEIGHT}',
                                     f'pan-right:{x + 8},10')
                nodes = {n['id']: n for n in page['nodes'] if n['id']}
                command = nodes['command']
                self.assertEqual(command['box'], [x, 0, visible, 32])
                self.assertEqual(command.get('reach', 0), run - visible)
                self.assertEqual(command.get('pan', 0), min(64, run - visible))
                self.assertEqual(nodes['go']['box'], [x + visible, 0, 64, 32])
                rows = ['abc'] if room >= 400 else ['ab', 'c']
                self.assertEqual(nodes['cards']['box'], [left, 40, room, 40 * len(rows) - 8])
                expected = Image.new('RGB', (width, HEIGHT - 40), 'white')
                for row, keys in enumerate(rows):
                    start = left + (room - (136 * len(keys) - 8)) // 2
                    for col, key in enumerate(keys):
                        x, y = start + 136 * col, row * 40
                        self.assertEqual(nodes[key]['box'], [x, y + 40, 128, 32])
                        expected.paste('#123456', (x, y, x + 128, y + 32))
                        expected.paste('#19ac73', (x + 32, y, x + 96, y + 32))
                actual = frame.crop((0, 40, width, HEIGHT))
                self.assertIsNone(ImageChops.difference(actual, expected).getbbox())

    def test_auto_margins_are_independent(self):
        for left, right, x in [('0', '0', 0), ('0', 'auto', 0),
                               ('auto', '0', 191), ('auto', 'auto', 95)]:
            with self.subTest(left=left, right=right):
                html = CENTER.replace('margin:0 auto', f'margin:0 {right} 0 {left}')
                page, frame = render(self.root, html, 511)
                expected = Image.new('RGB', (511, HEIGHT), 'white')
                expected.paste('#19ac73', (x, 0, x + 320, 48))
                check_box(page, frame, [x, 0, 320, 48], expected)

    def test_percent_max_border_and_scroll(self):
        html = '''<div id="box" style="width:65%;max-width:240px;height:250px;
            margin:0 auto;padding:5px 7px 11px 13px;border:2px solid #123456;
            background:#b8cae0"></div><div style="height:300px"></div>'''
        for width in (241, 369, 370, 511):
            w = min(width * 65 // 100, 240) + 24
            x = (width - w) // 2
            # Construct an unclipped document, then crop. Never use the
            # renderer's own scroll or clip calculations as the oracle.
            doc = Image.new('RGB', (width, 570), 'white')
            doc.paste('#123456', (x, 0, x + w, 270))
            doc.paste('#b8cae0', (x + 2, 2, x + w - 2, 268))
            for scroll in (0, 1, 78, 269, 270, 900):
                with self.subTest(width=width, scroll=scroll):
                    page, frame = render(self.root, html, width, f'scroll:{scroll}')
                    y = min(scroll, doc.height - HEIGHT)
                    self.assertEqual(page['scroll'], y)
                    check_box(page, frame, [x, 0, w, 270], doc.crop((0, y, width, y + HEIGHT)))

    def test_exact_fit_then_wrap(self):
        # Take glyph metrics as an input, not a property of the layout law.
        # The separate words and single space fit unwrapped at this size.
        style = '<style>div{font-size:16px;line-height:25px;text-align:center}</style>'
        probe = '<div>Test</div><div>text</div><div>Test text</div>'
        page, _ = render(self.root, style + probe, 320)
        widths = {r['text']: r['box'][2] for r in page['draws'] if r['kind'] == 2}
        fit = widths['Test text']
        self.assertGreater(fit, widths['Test'] + widths['text'])
        for w in (fit - 1, fit, fit + 1, fit + 2):
            with self.subTest(width=w):
                html = style + f'<div style="width:{w}px">Test text</div>'
                page, _ = render(self.root, html, 320)
                lines = ['Test', 'text'] if w < fit else ['Test text']
                expected = [(s, [(w - widths[s]) // 2, i * 25, widths[s], 25])
                            for i, s in enumerate(lines)]
                self.assertEqual([(r['text'], r['box']) for r in page['draws']], expected)

    def test_all_alpha_weights(self):
        # The renderer packs red and blue together. Model three independent
        # channels instead, with opposite gradients and both endpoint cases.
        fg, bg = (242, 8, 75), (19, 190, 157)
        image = Image.new('RGBA', (256, 20))
        image.putdata([(*fg, a) for a in range(256)] * 20)
        image.save(self.root / 'alpha.png')
        html = '<body style="margin:0;background:#13be9d"><img src="alpha.png"></body>'
        page, frame = render(self.root, html, 256)
        self.assertEqual([r['box'] for r in page['draws'] if r['kind'] == 3], [[0, 0, 256, 20]])
        expected = Image.new('RGB', (256, HEIGHT), bg)
        for alpha in range(256):
            weight = alpha + int(alpha >= 128)
            rgb = tuple((a * weight + b * (256 - weight)) // 256 for a, b in zip(fg, bg))
            expected.paste(rgb, (alpha, 0, alpha + 1, 20))
        self.assertIsNone(ImageChops.difference(frame, expected).getbbox())

    def test_clipped_image_keeps_source_coordinates(self):
        # Unequal source and destination aspect ratios and a nonintegral
        # horizontal scale make a stretched crop easy to distinguish.
        image = Image.new('RGB', (3, 5))
        image.putdata([(70 * x, 13, 60 * y) for y in range(5) for x in range(3)])
        image.save(self.root / 'colors.png')
        html = '''<body style="margin:0"><img width="91" height="305" src="colors.png">
            <div style="height:300px"></div></body>'''
        doc = Image.new('RGB', (256, 605), 'white')
        for y in range(305):
            for x in range(91):
                doc.putpixel((x, y), image.getpixel((x * 3 // 91, y * 5 // 305)))
        for top in (0, 63, 304, 305):
            with self.subTest(top=top):
                page, frame = render(self.root, html, 256, f'scroll:{top}')
                self.assertEqual(page['scroll'], top)
                expected = doc.crop((0, top, 256, top + HEIGHT))
                self.assertIsNone(ImageChops.difference(frame, expected).getbbox())

    def test_paint_and_hit_agree_at_scrolled_boundary(self):
        html = '''<style>body{margin:0}a{display:block;height:42px;background:#001122}
            #b{background:#33bbae} a{background:#ffaa00}</style>
            <body><a id="a" href="#a"></a><a id="b" href="#b"></a>
            <div style="height:300px"></div></body>'''
        page, frame = render(self.root, html, 256, 'scroll:31')
        self.assertEqual(page['scroll'], 31)
        # The later equal-rank rule wins for a, but not over the ID rule.
        for y, name, color in [(10, 'a', (255, 170, 0)), (11, 'b', (51, 187, 174))]:
            with self.subTest(y=y):
                self.assertEqual(frame.getpixel((14, y)), color)
                clicked, _ = render(self.root, html, 256, 'scroll:31', f'click:14,{y}')
                self.assertEqual(clicked['url'], '/index.html#' + name)


if __name__ == '__main__':
    if sys.argv[1:] == ['--all-widths']:
        limits = (HERE / 'browser.h').read_text()
        lo, hi = (int(re.search(rf'^#define {key}_WIDTH (\d+)u$', limits, re.M)[1])
                  for key in ('MIN', 'MAX'))
        if lo > hi:
            raise ValueError('empty viewport range')
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(check_center, range(lo, hi + 1)))
        print(f'{hi - lo + 1} widths ({lo}..{hi} x {HEIGHT}): boxes, draws and pixels match')
    else:
        unittest.main()
