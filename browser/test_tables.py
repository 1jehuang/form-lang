"""Offline table layout checks through the native browser CLI."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from PIL import Image


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()


def render(html, *actions):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        page = Path(directory) / 'page.html'
        frame = Path(directory) / 'frame.png'
        page.write_text(html, encoding='utf-8')
        cmd = [BROWSER, '--size', '800x480', '--snapshot', frame, '--dump', page]
        for action in actions:
            cmd.extend(['--action', action])
        data = json.loads(subprocess.check_output(cmd, timeout=15))
        with Image.open(frame) as image:
            pixels = image.convert('RGB')
    boxes = {n['id']: n['box'] for n in data['nodes'] if n['id']}
    return boxes, data['draws'], pixels


class TableTest(unittest.TestCase):
    def test_small_missing_icon_preserves_real_alt_text(self):
        _, draws, _ = render('''<img width=18 src="absent.png"><img width=28 alt="OK">
                              <img width=18 alt="WW"><img width=18 alt=""><img src="other.png">''')
        self.assertEqual([d['text'] for d in draws if d['text']], ['?', 'OK', 'W', '[image]'])

    def test_center_positions_grid_without_centering_cell_text(self):
        html = '''<center><table id=grid width="80%" cellspacing=0 cellpadding=0>
            <tr><td>Story</td><td align=right id=right>Rank</td></tr></table></center>
            <table id=hint align=center width=200><tr><td>Hint</td></tr></table>
            <center><table id=left width=180 style="margin:0;text-align:center"
              cellspacing=0 cellpadding=0><tr><td>Caption</td></tr></table></center>'''
        for actions in [(), ('resize:320x480',)]:
            boxes, draws, image = render(html, *actions)
            text = {d['text']: d['box'] for d in draws if d['text']}
            for key in ('grid', 'hint'):
                x, _, w, _ = boxes[key]
                self.assertEqual(x, (image.width - w) // 2)
            self.assertEqual(text['Story'][0], boxes['grid'][0])
            self.assertEqual(sum(text['Rank'][::2]), sum(boxes['right'][::2]))
            self.assertEqual(boxes['left'][0], 0)
            self.assertEqual(text['Caption'][0], (180 - text['Caption'][2]) // 2)

    def test_compact_columns_spans_and_reflow(self):
        html = '''
          <table cellspacing=3 cellpadding=3>
            <thead><tr><th id=all colspan=3>Reading list</th></tr></thead>
            <tbody><tr>
              <td id=rank>1.<span hidden>Very wide hidden label</span></td>
              <td id=icon><a href="#next"><div id=mark
                style="width:12px;height:10px;margin:0 2px;background:#123456"></div></a></td>
              <td id=title bgcolor="#e0f0ff"><b>An illustrated guide</b> to the trees
                and wildlife of the coast with notes on seasonal changes</td>
            </tr><tr><td id=pair colspan=2></td><td id=note>Field notes</td></tr>
            <tr><td id=last><span>108.</span></td><td id=blank></td><td id=next>More</td></tr>
            </tbody>
          </table>'''
        wide = render(html)
        narrow = render(html, 'resize:320x480')
        for boxes, draws, image in (wide, narrow):
            width = image.width
            x, y, rank, height = boxes['rank']
            icon = boxes['icon'][2]
            self.assertEqual(x, 3)
            number = next(d['box'] for d in draws if d['text'] == '108.')
            self.assertGreaterEqual(rank, number[2] + 6)
            self.assertGreaterEqual(icon, 12 + 4 + 6)
            self.assertEqual(boxes['icon'], [x + rank + 3, y, icon, height])
            start = x + rank + 3 + icon + 3
            self.assertEqual(boxes['title'], [start, y, width - start - 3, height])
            self.assertGreater(boxes['title'][2], width * 0.75)
            self.assertEqual(boxes['all'][2], width - 6)
            self.assertEqual(boxes['pair'][2], rank + 3 + icon)
            for cell, original in [('last', 'rank'), ('blank', 'icon'),
                                   ('next', 'title'), ('note', 'title')]:
                self.assertEqual(boxes[cell][::2], boxes[original][::2])
            self.assertEqual(image.getpixel((start, y)), (224, 240, 255))
            self.assertEqual(image.getpixel(tuple(boxes['mark'][:2])), (18, 52, 86))
        self.assertGreater(narrow[0]['title'][3], wide[0]['title'][3])
        self.assertEqual(render(html, 'resize:320x480', 'resize:800x480'), wide)

    def test_later_explicit_width_and_reversed_auto_columns(self):
        html = '''
          <table cellspacing=0 cellpadding=0>
            <tr><td id=a>Short</td><td id=b style="width:25%">Quarter</td>
                <td id=c>Collection of interesting specimens</td><td id=d>42</td></tr>
            <tr><td id=late width=91>Fixed</td><td colspan=3>Other entries</td></tr>
          </table>'''
        for actions in [(), ('resize:320x480',)]:
            boxes, _, image = render(html, *actions)
            widths = [boxes[key][2] for key in 'abcd']
            self.assertEqual(widths[:2], [91, image.width // 4])
            self.assertEqual(boxes['late'][2], 91)
            self.assertEqual(sum(widths), image.width)
            self.assertGreater(widths[2], widths[3] * 4)

    def test_redistribute_unused_width_before_wrapping(self):
        # These are child sizes, not requests on the columns themselves.
        # At 320px the equal shares rise from 80 to 103 to 112 to 120.
        cells = ''.join(f'<td id=c{i}><div style="width:{w}px"></div></td>'
                        for i, w in enumerate([10, 85, 105, 500]))
        boxes, _, _ = render(f'<table cellspacing=0 cellpadding=0><tr>{cells}</tr></table>',
                             'resize:320x480')
        self.assertEqual([boxes[f'c{i}'][2] for i in range(4)], [10, 85, 105, 120])

    def test_oversubscribed_grid_and_column_limit(self):
        cells = ''.join(f'<td id=c{i}></td>' for i in range(64))
        boxes, _, _ = render(f'''
          <table cellspacing=0 cellpadding=0><tr>
            <td id=a width=500></td><td id=b width=500></td><td id=c></td>
          </tr></table>
          <table cellspacing=0 cellpadding=0><tr>{cells}</tr>
            <tr><td colspan=64 id=span>Across</td></tr></table>''', 'resize:321x480')
        self.assertEqual([boxes[key][2] for key in 'abc'], [160, 160, 1])
        left = 0
        for i in range(64):
            x, _, w, _ = boxes[f'c{i}']
            self.assertEqual(x, left)
            self.assertGreater(w, 0)
            left += w
        self.assertEqual((left, boxes['span'][2]), (321, 321))

    def test_nested_grids_keep_independent_columns(self):
        html = 'Innermost'
        for i in range(12):
            html = (f'<table cellspacing=0 cellpadding=0><tr><td id=n{i}>1.</td>'
                    f'<td id=v{i}>{html}</td></tr></table>')
        boxes, draws, _ = render(html, 'resize:320x480')
        room = 320
        for i in reversed(range(12)):
            label = boxes[f'n{i}'][2]
            self.assertGreater(label, 0)
            self.assertLess(label, room // 4)
            room -= label
            self.assertEqual(boxes[f'v{i}'][2], room)
        self.assertEqual([d['text'] for d in draws].count('Innermost'), 1)

    def test_only_empty_buttons_use_aria_label(self):
        _, draws, _ = render('''
          <table><tr><td><button aria-label="Search"><span></span></button></td>
            <td><button aria-label="ignored"><b>Read</b> more</button></td>
            <td><input type=button value="Save" aria-label="ignored"></td>
            <td><button aria-label=""></button></td>
            <td><input placeholder="Query" aria-label="ignored"></td></tr></table>''')
        self.assertEqual([d['text'] for d in draws if d['text']],
                         ['Search', 'Read more', 'Save', 'Button', 'Query'])


if __name__ == '__main__':
    unittest.main()
