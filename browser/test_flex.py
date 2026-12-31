"""Flex geometry and fallback through the native browser's retained list."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()


def render(html):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        page = Path(directory) / 'page.html'
        page.write_text(html, encoding='utf-8')
        data = json.loads(subprocess.check_output([BROWSER, '--dump', page], timeout=15))
    boxes = {n['id']: n['box'] for n in data['nodes'] if n['id']}
    return boxes, data['draws']


class FlexTest(unittest.TestCase):
    def test_grow_gap_insets_and_stretch(self):
        boxes, draws = render('''
            <style>
              #row {display:flex;width:370px;border:1px solid black;padding:5px;gap:3px 11px}
              #fixed {width:36px;height:18px;border:1px solid black;padding:5px}
              #part {flex:1;background:tomato}
              #rest {flex:2 1 0%}
            </style>
            <div id=row>
              <div id=fixed></div> <div hidden>omitted</div>
              <section id=part>part</section><div id=rest>rest</div>
            </div><div id=after>after</div>''')
        self.assertEqual(boxes['row'], [0, 0, 382, 42])
        self.assertEqual(boxes['fixed'], [6, 6, 48, 30])
        self.assertEqual(boxes['part'], [65, 6, 100, 30])
        self.assertEqual(boxes['rest'], [176, 6, 200, 30])
        self.assertEqual(boxes['after'][1], 42)
        self.assertIn(boxes['part'], [d['box'] for d in draws if d['kind'] == 1])

    def test_natural_inline_size_and_alignment_move_text_and_link(self):
        boxes, draws = render('''
            <nav style="display:flex;width:360px;height:80px;line-height:20px;
                        align-items:center;justify-content:space-between;gap:12px">
              <a id=link href="#end">alpha   <b id=bold>bold</b></a>
              <span id=end style="width:50px;height:40px">end</span>
            </nav>''')
        x, y, w, h = boxes['bold']
        self.assertEqual((y, h), (30, 20))
        self.assertEqual(boxes['link'], [0, 30, x + w, 20])
        self.assertEqual(boxes['end'], [310, 20, 50, 40])
        self.assertIn(boxes['link'], [d['box'] for d in draws if d['kind'] == 1])
        self.assertEqual([d['box'] for d in draws if d['text'] == 'bold'], [boxes['bold']])

    def test_nested_percent_basis_auto_margin_and_remainder(self):
        boxes, _ = render('''
            <div style="display:flex;width:320px;gap:10px">
              <div id=left style="flex:0 0 25%"></div>
              <div id=right style="display:flex;width:120px;margin-left:auto;gap:9px">
                <div id=a style="flex:1;height:24px"></div><div id=b style="flex:1"></div>
              </div>
            </div>''')
        self.assertEqual(boxes['left'], [0, 0, 80, 24])
        self.assertEqual(boxes['right'], [200, 0, 120, 24])
        self.assertEqual(boxes['a'], [200, 0, 55, 24])
        self.assertEqual(boxes['b'], [264, 0, 56, 24])

    def test_column_uses_row_gap_and_main_axis_centering(self):
        boxes, draws = render('''
            <div style="display:flex;flex-flow:nowrap column;width:220px;height:100px;
                        justify-content:center;align-items:flex-end;gap:8px 30px">
              <div id=a style="width:80px;height:20px"></div>
              <div id=b style="width:50px;height:32px;background:gold"></div>
            </div>''')
        self.assertEqual(boxes['a'], [140, 20, 80, 20])
        self.assertEqual(boxes['b'], [170, 48, 50, 32])
        self.assertEqual([d['box'] for d in draws], [boxes['b']])

    def test_anonymous_text_next_to_named_items(self):
        boxes, draws = render('''<div style="display:flex;gap:7px;line-height:22px">
            visible text<div id=a style="width:56px">one</div>
            <div id=b style="width:55px">two</div></div>''')
        text, = (d for d in draws if d['text'] == 'visible text')
        self.assertEqual(boxes['a'], [text['box'][2] + 7, 0, 56, 22])
        self.assertEqual(boxes['b'], [boxes['a'][0] + 63, 0, 55, 22])

    def test_wrap_exact_fit_and_last_row_justification(self):
        for width in (117, 118, 119):
            with self.subTest(width=width):
                boxes, draws = render(f'''<nav id=n style="display:flex;flex-wrap:wrap;
                        justify-content:center;width:{width}px;gap:9px 7px;line-height:20px">
                    <a id=a href="#a" style="width:56px">one</a>
                    <a id=b href="#b" style="width:55px">two</a>
                    <a id=c href="#c" style="width:90px">three</a></nav>
                    <div id=after></div>''')
                rows = 2 if width >= 118 else 3
                left = (width - (118 if rows == 2 else 56)) // 2
                self.assertEqual(boxes['a'], [left, 0, 56, 20])
                self.assertEqual(boxes['b'], [left + 63, 0, 55, 20] if rows == 2
                                 else [(width - 55) // 2, 29, 55, 20])
                self.assertEqual(boxes['c'], [(width - 90) // 2, (rows-1)*29, 90, 20])
                self.assertEqual(boxes['after'][1], (rows-1)*29 + 20)
                self.assertEqual([d['box'] for d in draws if d['kind'] == 1],
                                 [boxes[k] for k in ('a', 'b', 'c')])
                self.assertEqual([d['text'] for d in draws if d['kind'] == 2],
                                 ['one', 'two', 'three'])

    def test_unsupported_lines_keep_ordinary_flow(self):
        pair = '<div id=a style="width:56px">one</div><div id=b style="width:55px">two</div>'
        for style, children in [('flex-wrap:wrap-reverse', pair), ('flex-flow:row-reverse', pair),
                                ('width:100px', pair), ('flex-flow:column wrap', pair),
                                ('', pair + '<input value=x>'), ('', '<div>x</div>' * 33)]:
            with self.subTest(style=style, children=children[:50]):
                page = f'<div id=p style="display:MODE;gap:7px;{style}">{children}</div>'
                self.assertEqual(render(page.replace('MODE', 'flex')),
                                 render(page.replace('MODE', 'block')))


if __name__ == '__main__':
    unittest.main()
