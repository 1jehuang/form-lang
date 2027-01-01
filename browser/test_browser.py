"""Offline CLI acceptance tests. Build first with python3 -B browser/build.py."""

import ast
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from PIL import Image


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv("FORM_BROWSER", HERE / "out/form-browser")).resolve()
GUEST = HERE.parent / "scripts/kernel/browser_guest.py"


def visible(page):
    return " ".join(d["text"] for d in page["draws"] if d["text"])


def click(node, scroll=0):
    x, y, w, h = node["box"]
    return f"click:{x + w // 2},{y + h // 2 - scroll}"


class BrowserTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(dir=os.getenv("JCODE_SCRATCH_DIR"))
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name).resolve()
        self.site = self.work / "site"
        (self.site / "notes").mkdir(parents=True)
        self.start = self.site / "index.html"

    def help_pages(self):
        # Use the actual Help workload without importing the guest build machinery.
        paths = {"HOME": self.start, "TOOLS": self.site / "notes/tools.html"}
        for stmt in ast.parse(GUEST.read_text()).body:
            if isinstance(stmt, ast.Assign) and isinstance(stmt.targets[0], ast.Name):
                path = paths.pop(stmt.targets[0].id, None)
                if path:
                    path.write_text(ast.literal_eval(stmt.value))
        self.assertFalse(paths, f"Missing Help literals: {list(paths)}")

    def browse(self, *events, size="640x640", png=None, error=None, bundled=False):
        cmd = [BROWSER, "--size", size, "--dump"]
        if not bundled:
            cmd.append(self.start)
        for event in events:
            cmd.extend(["--action", event])
        if png:
            cmd.extend(["--snapshot", png])
        env = {k: v for k, v in os.environ.items() if k not in ("DISPLAY", "WAYLAND_DISPLAY")}
        result = subprocess.run(cmd, cwd=self.work, env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, encoding="utf-8", timeout=10)
        if error:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn(error, result.stderr)
            self.assertFalse(result.stdout)
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        return json.loads(result.stdout)

    def frame(self, *events):
        png = self.work / "frame.png"
        page = self.browse(*events, png=png)
        with Image.open(png) as image:
            self.assertEqual(image.size, (page["width"], page["height"]))
            pixels = image.convert("RGB")
        png.unlink()
        return page, pixels

    def check_header(self, page, image, color):
        header = next(n for n in page["nodes"] if n["tag"] == "td")
        x, y, w, h = header["box"]
        self.assertGreater(w, page["width"] * 0.9)
        self.assertEqual(image.getpixel((0, 0)), (245, 243, 238))
        crop = image.crop((x, y, x + w, y + h))
        colors = {rgb: count for count, rgb in crop.getcolors(w * h)}
        self.assertGreater(colors.get(color, 0), w * h // 2)
        self.assertGreater(colors.get((255, 255, 255), 0), 0)

    def test_bundled_sighting_preview_card_and_query(self):
        def run(*actions, size='960x720'):
            page = self.browse('tab', 'tab', 'tab', 'enter', *actions, size=size, bundled=True)
            self.assertEqual(page['message'], '')
            return page

        for size, rows in [('320x720', 3), ('960x720', 1)]:
            form = run(size=size)
            self.assertEqual(form['url'], '/sighting.html')
            controls = {n['id']: n for n in form['nodes'] if n['tag'] == 'input'}
            labels = {d['text']: d for d in form['draws'] if d['text']}
            self.assertEqual(len({n['box'][1] for n in controls.values() if 'checked' in n
                                  and n['id'] != 'flight'}), rows)
            for key, text in [('garden', 'Garden'), ('woods', 'Woodland'), ('lake', 'Lakeshore')]:
                x, y, w, h = controls[key]['box']
                tx, ty, _, th = labels[text]['box']
                self.assertLessEqual(x + w, tx)
                self.assertEqual(y + h//2, ty + th//2)
            chosen = run(click(labels['Lakeshore']), size=size)
            self.assertEqual([n['id'] for n in chosen['nodes'] if n.get('checked')], ['lake'])

        steps = ['tab', 'tab', 'replace:Red Kite', 'tab', 'tab', 'enter', 'tab', 'tab',
                 'enter', 'tab', 'enter']
        preview = run(*steps)
        self.assertIn('Red Kite / Woodland / In flight', visible(preview))
        self.assertEqual(next(n['fill'] for n in preview['nodes'] if n['id'] == 'note'), 0xDEF6ED)
        steps += ['tab', 'enter']
        card = run(*steps)
        search = '?bird=Red+Kite&habitat=Woodland&flight=In+flight'
        self.assertEqual((card['url'], card['title']), ('/card.html' + search, 'Red Kite / Sighting card'))
        self.assertIn('Woodland / In flight', visible(card))
        self.assertNotIn(search, visible(card))
        reveal = ['tab', 'tab', 'enter']
        self.assertIn(search, visible(run(*steps, *reveal)))
        self.assertNotIn(search, visible(run(*steps, *reveal, 'enter')))
        self.assertEqual(run(*steps, 'back', 'forward')['title'], card['title'])

    def test_help_tables_and_reflow(self):
        self.help_pages()
        wide, initial = self.frame()
        narrow, small = self.frame("resize:320x640")
        restored, final = self.frame("resize:320x640", "resize:640x640")
        frames = [(640, wide, initial), (320, narrow, small), (640, restored, final)]
        for width, page, image in frames:
            self.assertEqual(page["width"], width)
            self.assertEqual(page["title"], "Desktop")
            self.assertIn("Tools & limits", visible(page))
            self.assertIn("\u00a0", visible(page))
            self.check_header(page, image, (24, 55, 86))
            for draw in page["draws"]:
                x, _, w, _ = draw["box"]
                self.assertLessEqual(x + w, width, draw)
            outer, inner = [n["box"] for n in page["nodes"] if n["tag"] == "table"]
            self.assertLess(inner[2], outer[2])
            cells = [n["box"] for n in page["nodes"] if n["tag"] == "td"][2:]
            self.assertEqual(len(cells), 10)
            top = inner[1]
            for left, right in zip(cells[::2], cells[1::2]):
                x, y, w, h = left
                self.assertEqual((x, y), (inner[0], top))
                self.assertAlmostEqual(w / inner[2], 0.35, delta=0.01)
                self.assertGreater(h, 0)
                self.assertEqual(right, [x + w, y, inner[2] - w, h])
                top += h
            self.assertEqual(top, inner[1] + inner[3])
        self.assertGreater(narrow["bottom"], wide["bottom"])
        self.assertEqual(restored["draws"], wide["draws"])
        self.assertEqual(final, initial)

    def test_help_keyboard_and_pointer(self):
        self.help_pages()
        focused = self.browse("tab", size="640x240")
        label = next(n for n in focused["nodes"] if n["text"] == "Tools & limits")
        self.assertGreaterEqual(focused["focus"], 0)
        self.assertEqual(label["link"], focused["focus"])
        self.assertEqual(focused["nodes"][focused["focus"]]["href"], "notes/tools.html")
        scroll = focused["scroll"]
        self.assertGreater(scroll, 0)
        target = click(label, scroll)
        tools = self.browse(f"scroll:{scroll}", target, size="640x240")
        self.assertEqual(tools["title"], "Tools")
        self.assertEqual(self.browse(target, size="640x240")["title"], "Desktop")
        tools, image = self.frame("tab", "enter")
        self.assertEqual(tools["title"], "Tools")
        self.assertIn("form --check --kind rows /double.form", visible(tools))
        self.assertIn("../index.html", [n["href"] for n in tools["nodes"]])
        self.check_header(tools, image, (0, 100, 94))
        self.assertEqual(self.browse("tab", "enter", "tab", "enter")["title"], "Desktop")

    def test_history_restores_scroll_and_discards_forward_branch(self):
        self.help_pages()
        (self.site / "other.html").write_text("<title>Other</title>")
        back = ["scroll:110", "open:notes/tools.html", "scroll:75", "back"]
        home = self.browse(*back, size="640x240")
        self.assertEqual((home["title"], home["scroll"]), ("Desktop", 110))
        tools = self.browse(*back, "forward", size="640x240")
        self.assertEqual((tools["title"], tools["scroll"]), ("Tools", 75))
        branch = [*back, "open:other.html"]
        self.assertEqual(self.browse(*branch, size="640x240")["title"], "Other")
        self.browse(*branch, "forward", size="640x240", error="history boundary")

    def test_sibling_assets_and_local_root(self):
        self.start.write_text('<a href="notes/story.html">Read</a>')
        (self.site / "notes/story.html").write_text('''
            <link rel="stylesheet" href="../assets/look.css">
            <p id="panel">Visible</p><p class="hidden">Secret</p>
            <img src="../assets/photo.png" alt="missing"><img src="broken.png" alt="fallback">''')
        assets = self.site / "assets"
        assets.mkdir()
        (assets / "look.css").write_text('''
            #panel {color:#152637; background-color:#ee9911}
            p {color:red} .hidden {display:none}''')
        Image.new("RGB", (23, 15), "#ee1224").save(assets / "photo.png")
        (self.site / "notes/broken.png").write_bytes(b"not an image")
        page, image = self.frame("tab", "enter")
        self.assertEqual(visible(page), "Visible fallback")
        panel = next(n for n in page["nodes"] if n["id"] == "panel")
        self.assertEqual(panel["ink"], 0x152637)
        x, y, w, h = panel["box"]
        self.assertEqual(image.getpixel((x + w // 2, y + h // 2)), (238, 153, 17))
        photo = next(n for n in page["nodes"] if n["tag"] == "img")
        x, y, w, h = photo["box"]
        self.assertEqual((w, h), (23, 15))
        self.assertEqual(image.getpixel((x + w // 2, y + h // 2)), (238, 18, 36))
        (self.work / "other").mkdir()
        (self.work / "other/index.html").write_text("Outside site")
        self.browse("open:../other/index.html", error="Invalid URL")

    def test_input_inline_and_registered_clicks(self):
        self.start.write_text('''
            <title>Test</title><input id="name" value="initial">
            <button onclick="document.title = document.getElementById('name').value">Set</button>
            <button id="add">Add</button>
            <button disabled id="off" onclick="document.title='bad'">Off</button>
            <p id="result">idle</p>
            <script>
              let i = 0;
              const result = document.querySelector('#result');
              document.getElementById('add').onclick = () => {
                i++; result.textContent = 'count=' + i;
              };
            </script>''')
        edit = ["tab", "replace:Zo", "type:ë😀", "erase", "tab", "enter"]
        page = self.browse(*edit)
        ids = {n["id"]: n for n in page["nodes"] if n["id"]}
        self.assertEqual(ids["name"]["value"], "Zoë")
        self.assertEqual(page["title"], "Zoë")
        self.assertIn("idle", visible(page))
        counted = self.browse(*edit, click(ids["add"]), "enter", click(ids["off"]))
        self.assertEqual(counted["message"], "")
        self.assertEqual(counted["title"], "Zoë")
        self.assertIn("count=2", visible(counted))
        self.assertNotIn("idle", visible(counted))

    def test_find_across_styles_and_wraps_in_both_directions(self):
        self.start.write_text('''<p>Try a <b>BLUE</b>   bird here.</p>
            <div style="height:450px"></div><p>Blue bird and blue bird.</p>
            <p hidden>blue bird</p><p>blue</p><p>bird</p>''')
        search = ['find:Blue  Bird']
        for event, status, below in [('', '1 of 3', False), ('find-prev', '3 of 3', True),
                                     ('find-next', '1 of 3', False), ('find-next', '2 of 3', True),
                                     ('find-next', '3 of 3', True), ('find-next', '1 of 3', False)]:
            if event:
                search.append(event)
            page = self.browse(*search, size='180x120')
            self.assertEqual(page['status'], status)
            self.assertEqual(page['scroll'] > 200, below)
            self.assertEqual(page['selection'], '')
        self.start.write_text('<p style="width:52px">café <i>blue</i>bird</p>')
        self.assertEqual(self.browse('find:café bluebird')['status'], '1 of 1')
        self.assertEqual(self.browse('find:missing')['status'], 'No match')

    def test_find_exact_range_and_prefix_fallback(self):
        self.start.write_text('<p style="font-family:monospace">ababaBAc abABac</p><p>' +
                              ('x' * 512) + '</p>')
        initial, original = self.frame()
        match, highlighted = self.frame('find:ABABAC')
        self.assertEqual(match['status'], '1 of 2')
        self.assertEqual(match['draws'], initial['draws'])
        x, y, w, _ = next(d['box'] for d in match['draws'] if d['text'] == 'ababaBAc abABac')
        self.assertEqual(w % 15, 0)
        unit = w // 15
        tinted = [i for i in range(w) if original.getpixel((x+i,y)) != highlighted.getpixel((x+i,y))]
        self.assertEqual(tinted, list(range(2 * unit, 8 * unit)))
        self.assertEqual(self.browse('find:' + 'x'*128, 'find-prev')['status'], '4 of 4')
        self.assertEqual(self.browse('find:   ')['status'], 'No match')
        self.browse('find:' + 'x'*129, error='action 1 failed')

    def test_viewport_units_and_height_queries_recompute_on_resize(self):
        self.start.write_text('''<style>
            #box {width:25vmin; height:12.5vmax; margin:10vh 0 0 5vw; font-size:5vh}
            @media (min-height: 400px) {#box {color:#2468ac}}
            @media (max-height: 400px) {#box {background:#aceace}}
            </style><div id=box></div>''')
        for size, box, font, tall, short in [
                ('800x400', [40, 40, 100, 100], 20, True, True),
                ('320x640', [16, 64, 80, 80], 32, True, False),
                ('640x320', [32, 32, 80, 80], 16, False, True)]:
            with self.subTest(size=size):
                page = self.browse('resize:' + size)
                node = next(n for n in page['nodes'] if n['id'] == 'box')
                self.assertEqual((node['box'], node['font']), (box, font))
                self.assertEqual(node['ink'] == 0x2468ac, tall)
                self.assertEqual(node['fill'] == 0xaceace, short)

    def test_percentage_height_needs_a_definite_parent(self):
        self.start.write_text('''<html style="height:100%"><body style="margin:0">
            <form><input type=submit id=auto style="height:100%" value="Go"></form>
            <div style="height:80px"><div id=half style="height:50%"></div></div>
            <div><div id=viewport style="height:25vh"></div></div>
            <p id=story>First paragraph</p></body></html>''')
        for height in (400, 640):
            page = self.browse(f'resize:360x{height}')
            boxes = {n['id'] or n['tag']: n['box'] for n in page['nodes']}
            self.assertEqual(boxes['html'][3], height)
            self.assertLess(boxes['auto'][3], 50)
            self.assertEqual(boxes['half'][3], 40)
            self.assertEqual(boxes['viewport'][3], height // 4)
            self.assertLess(sum(boxes['story'][1::2]), height)

    def test_navigation_list_spacing_and_author_overrides(self):
        self.start.write_text('''<nav><ul>
            <li id=a><a href="#one">Chapter one</a></li><li id=b>Second</li><li hidden>Gone</li>
            <li id=forced style="display:list-item">Third</li></ul></nav>
            <div role=navigation><ol><li id=left>Index</li><li id=right>Tools</li></ol></div>
            <ul><li id=plain>Plain</li></ul>
            <nav><ul style="display:flex"><li id=flex>Flex</li></ul></nav>''')
        page = self.browse()
        ids = {n['id']: n for n in page['nodes'] if n['id']}
        for first, following in [('a', 'b'), ('left', 'right')]:
            x, y, w, _ = ids[first]['box']
            self.assertEqual(ids[following]['box'][:2], [x+w+8, y])
        self.assertNotIn('Gone', visible(page))
        for key in ['forced', 'plain', 'flex']:
            self.assertEqual(ids[key]['display'], 11)
        small = self.browse('resize:160x480')
        tight = {n['id']: n['box'] for n in small['nodes'] if n['id']}
        self.assertEqual(tight['a'][0], tight['b'][0])
        self.assertLess(tight['a'][1], tight['b'][1])
        self.assertEqual(page['draws'], self.browse('resize:160x480', 'resize:640x640')['draws'])

    def test_inline_margins_separate_links_not_hit_areas(self):
        self.start.write_text('''<b style="margin-right:7px"><a href="first.html">First</a></b><a
            style="margin-left:5px" href="next.html">Next</a>''')
        (self.site / 'next.html').write_text('Next page')
        page = self.browse()
        a, b = [n for n in page['nodes'] if n['tag'] == 'a']
        x, y, w, h = a['box']
        self.assertEqual(b['box'][:2], [x+w+12, y])
        self.assertEqual(self.browse(f'click:{x+w+6},{y+h//2}')['url'], '/index.html')
        self.assertEqual(self.browse(click(b))['url'], '/next.html')

    def test_screen_styles_ignore_dark_print_and_disabled_sheets(self):
        (self.site / 'dark.css').write_text('html, body {background:#222}')
        (self.site / 'day.css').write_text('body {background:white; color:black}')
        # Non-screen styles must not consume the bounded requests ahead of
        # the usable sheet. A dark-only sheet must not recolor the canvas.
        self.start.write_text('<html><head>' +
            '<link rel=stylesheet media=print href="dark.css">' * 24 + '''
            <link rel=stylesheet media="only screen and (prefers-color-scheme: light)" href="day.css">
            <link rel=stylesheet media="(PREFERS-COLOR-SCHEME: dark)" href="dark.css">
            <link rel=stylesheet disabled href="dark.css">
            <style media="print, (prefers-color-scheme:dark)">body {background:#333}</style>
            <style type="text/plain">body {color:white}</style>
            </head><body><h1>Read this</h1></body></html>''')
        page, image = self.frame()
        self.assertEqual(image.getpixel((0, 0)), (255, 255, 255))
        heading = next(n for n in page['nodes'] if n['tag'] == 'h1')
        self.assertEqual(heading['ink'], 0)
        x, y, w, h = heading['box']
        colors = image.crop((x, y, x + w, y + h)).getcolors(w * h)
        self.assertIn((0, 0, 0), [rgb for _, rgb in colors])

    def test_link_and_style_order_and_media_survive_resize(self):
        (self.site / 'base.css').write_text('p {color:#012345; background:#abc} /* unfinished')
        (self.site / 'small.css').write_text('p {color:#123456; background:#def}')
        self.start.write_text('''<style>p {color:red}</style>
            <link rel=stylesheet href="base.css">
            <style media="screen">p {background:#cde}</style>
            <link rel=stylesheet media="print, SCREEN and (max-width: 400px)" href="small.css">
            <style media="(min-width: 400px) and (min-height: 220px)">
              @media (prefers-color-scheme: light) { p {background:#456} }
            </style><p>Sample</p>''')
        for steps, ink, fill in [([], 0x012345, 0x445566),
                                 (['resize:399x220'], 0x123456, 0xddeeff),
                                 (['resize:400x220'], 0x123456, 0x445566),
                                 (['resize:320x220', 'resize:480x219'], 0x012345, 0xccddee)]:
            with self.subTest(steps=steps):
                page = self.browse(*steps)
                p = next(n for n in page['nodes'] if n['tag'] == 'p')
                self.assertEqual((p['ink'], p['fill']), (ink, fill))

    def test_media_conditions_reject_partial_matches(self):
        bad = ['print', 'only', 'screen and', 'screen junk', '(max-width: 639.99px)',
               '(min-width:640.01px)', 'screen and (orientation: landscape)',
               '(prefers-color-scheme: light) trailing', '(prefers-color-scheme:lightx)',
               '(min-width:20px) and (prefers-color-scheme:dark)', 'not screen']
        wrong = ''.join('@media ' + q + '{p {color:red}}' for q in bad)
        self.start.write_text('''<style>
            @media print, only screen and (min-width:640px) and (max-height:640px) {
              p {color:#112233}
            }
            @media(prefers-color-scheme:light) {p {background:#abcdef}}
            @supports (color:red) {p {color:red}}
            ''' + wrong + '</style><p>Sample</p>')
        p = next(n for n in self.browse()['nodes'] if n['tag'] == 'p')
        self.assertEqual((p['ink'], p['fill']), (0x112233, 0xabcdef))

    def test_light_dark_chooses_valid_light_arm_and_keeps_fallbacks(self):
        self.start.write_text('''<html><head><style>
            html {background:light-dark(#eee,#222)}
            body {font:16px/1.6 sans-serif; max-width:26em; margin:auto; padding:25vh 2em 2em}
            p {color:LIGHT-DARK( rgb(10, 20, 30), rgb(210, 225, 240) )}
            #keep {color:green; color:light-dark(red,bad); color:light-dark(red,blue,grey);
                   color:light-dark(red); color:light-dark(,blue)}
            </style></head><body><p id=main>Centered</p><p id=keep>Fallback</p></body></html>''')
        page, image = self.frame()
        self.assertEqual(image.getpixel((0, 0)), (238, 238, 238))
        nodes = {n['id']: n for n in page['nodes'] if n['id']}
        self.assertEqual(nodes['main']['ink'], 0x0a141e)
        self.assertEqual(nodes['keep']['ink'], 0x008000)
        self.assertEqual(nodes['main']['box'][:3], [112, 168, 416])

    def test_live_hover_cascade_ancestor_and_cleanup(self):
        self.start.write_text('''<style>
            section {background:#eeeeee}
            section:hover {background:#abcdef}
            a:hover b {color:#ef2345; font-size:24px}
            #plain:hover {color:#345678}
            </style><section id=box><a href="next.html"><b id=label>Open</b></a>
            <p id=plain>Details</p></section>''')
        initial, frame = self.frame()
        ids = {n['id']: n for n in initial['nodes'] if n['id']}
        over_link, over_plain = [click(ids[key]).replace('click:', 'hover:')
                                 for key in ('label', 'plain')]
        hover, active = self.frame(over_link, over_link)
        styled = {n['id']: n for n in hover['nodes'] if n['id']}
        self.assertEqual(hover['status'], 'next.html')
        self.assertEqual(styled['label']['ink'], 0xef2345)
        self.assertGreater(styled['label']['box'][2], ids['label']['box'][2])
        self.assertEqual(styled['box']['fill'], 0xabcdef)
        self.assertIn((239, 35, 69), [rgb for _, rgb in active.getcolors(640 * 640)])
        plain = self.browse(over_plain)
        self.assertEqual(next(n['ink'] for n in plain['nodes'] if n['id'] == 'plain'), 0x345678)
        for off in ('hover:640,640', 'scroll:10'):
            restored, pixels = self.frame(over_link, off)
            self.assertEqual((restored['draws'], pixels), (initial['draws'], frame))
        self.assertEqual(self.browse('select-all', over_plain)['selection'], 'Open\nDetails')

    def test_focus_changes_layout_and_field_clipping(self):
        self.start.write_text('''<style>input {width:65px} input:focus {width:120px}
            button:focus {background:#9abcef}</style>
            <input id=f value="abcdefghijklmnopqrstuvwxyZ"><button id=b>Next</button>''')
        normal, focused, moved = (self.browse(*steps) for steps in [[], ['tab'], ['tab','tab']])
        def field(page):
            return next(n for n in page['nodes'] if n['id'] == 'f')['box']
        self.assertEqual(field(normal), field(moved))
        self.assertEqual(field(focused)[2] - field(normal)[2], 55)
        self.assertTrue(visible(focused).split()[0].endswith('Z'))
        self.assertTrue(visible(moved).startswith('abc'))
        self.assertEqual(moved['nodes'][moved['focus']]['fill'], 0x9abcef)
        self.assertEqual(field(self.browse(click({'box': field(normal)}))), field(focused))

    def selection_page(self):
        self.start.write_text('''<title>Copy from page</title>
            <p><a href="linked.html">Lemon</a> <b>café</b> 🐦</p><p>Hello <i>world</i>!</p>
            <p><input id="name" value="seed">
            <button onclick="document.title = document.getElementById('name').value">Show</button></p>''')
        (self.site / 'linked.html').write_text('<title>Linked</title><p>Other page</p>')
        page, image = self.frame()
        runs = {d['text']: d['box'] for d in page['draws'] if d['kind'] == 2}
        return page, image, runs

    def test_drag_selection_in_both_directions_and_invalidation(self):
        baseline, original, runs = self.selection_page()
        x, y, w, h = runs['café']
        sx, sy, *_ = runs['Lemon']
        start, end = f'{sx},{sy+1}', f'{x+w},{y+h//2}'
        for a, b in [(start, end), (end, start)]:
            actions = [f'select:{a}', f'extend:{b}']
            page, selected = self.frame(*actions)
            self.assertEqual(page['url'], '/index.html')
            self.assertEqual(page['selection'], 'Lemon café')
            self.assertEqual(page['draws'], baseline['draws'])
            self.assertNotEqual(selected.getpixel((x, y)), original.getpixel((x, y)))
            self.assertEqual(selected.getpixel((x+w, y)), original.getpixel((x+w, y)))
            cleared, image = self.frame(*actions, 'clear-selection')
            self.assertEqual(cleared['selection'], '')
            self.assertEqual(image, original)
        self.assertEqual(self.browse('select-all')['selection'], 'Lemon café 🐦\nHello world!')
        for event in ['tab', 'resize:320x180', 'click:400,180', 'open:linked.html']:
            self.assertEqual(self.browse('select-all', event)['selection'], '', event)

    def test_selection_scrolled_bounded_and_unicode_safe(self):
        self.start.write_text('<div style="height:800px"></div><p>αβ🐦é</p>')
        page = self.browse('scroll:780', size='320x120')
        x, y, w, h = next(d['box'] for d in page['draws'] if d['text'])
        y += h // 2 - page['scroll']
        for i in range(x, x+w+1):
            result = self.browse('scroll:780', f'select:{x},{y}', f'extend:{i},{y}', size='320x120')
            self.assertTrue('αβ🐦é'.startswith(result['selection']))
        self.assertEqual(result['selection'], 'αβ🐦é')
        self.start.write_text('<p>' + '🐦' * 17000 + '</p>')
        self.assertEqual(self.browse('select-all')['selection'], '🐦' * (65535 // 4))

    @unittest.skipUnless(all(shutil.which(tool) for tool in ('xvfb-run', 'xdotool', 'xauth')),
                         'requires private Xvfb and xdotool')
    def test_window_drag_copy_paste_and_links(self):
        # Never send keys to the host display. Use real SDL input, an isolated
        # clipboard and a page title set by our local Form script interpreter.
        _, _, runs = self.selection_page()
        x, y, w, h = runs['Lemon']
        end = runs['café'][0] + runs['café'][2]
        bar = 90
        script = r'''
            set -eu
            "$1" --size 650x360 "$2" & pid=$!
            trap 'kill "$pid" 2>/dev/null || :' EXIT
            window() {
                for i in {1..80}; do
                    id=$(xdotool search --onlyvisible --pid "$pid" --name "^$1 [|] Form Browser$" | head -1)
                    if test -n "$id"; then return 0; fi
                    kill -0 "$pid" || return 1
                    sleep .05
                done
                xdotool search --onlyvisible --pid "$pid" --name . getwindowname %@ >&2 || :
                return 1
            }
            window 'Copy from page'
            xdotool windowfocus "$id" mousemove --window "$id" "$3" "$4" mousedown 1 \
                    mousemove --window "$id" "$5" "$4" mouseup 1
            xdotool key --delay 60 ctrl+c Tab Tab ctrl+a ctrl+v Tab space
            window 'Lemon café'
            xdotool mousemove --window "$id" "$6" "$4" click 2
            window Linked
            xdotool key ctrl+w
            window 'Lemon café'
            xdotool click 1
            window Linked
            xdotool key ctrl+bracketleft
            window 'Copy from page'
            xdotool key ctrl+q
            wait "$pid"
            trap - EXIT
        '''
        # Xvfb can exit after its launcher returns. Do not start GLX or a
        # Mesa shader-cache writer that could race scratch teardown.
        env = dict(PATH=os.environ['PATH'], LC_ALL='C.UTF-8', TMPDIR=str(self.work),
                   HOME=str(self.work), SDL_VIDEODRIVER='x11', SDL_RENDER_DRIVER='software',
                   MESA_SHADER_CACHE_DISABLE='true')
        server = '-screen 0 1024x768x24 -nolisten tcp -extension GLX'
        result = subprocess.run(['xvfb-run', '-a', '-s', server, 'bash', '-c', script, 'browser-test',
                                 BROWSER, self.start, str(x + 1), str(bar + y + h//2),
                                 str(end), str(x + w//2)], cwd=self.work, env=env,
                                capture_output=True, timeout=30)
        self.assertEqual(result.returncode, 0, result.stderr)

    @unittest.skipUnless(all(shutil.which(tool) for tool in ('xvfb-run', 'xdotool', 'xauth')),
                         'requires private Xvfb and xdotool')
    def test_local_vault_gesture_does_not_forward_fields_or_files(self):
        helper = self.work / '.local/bin/jcode-vault'
        helper.parent.mkdir(parents=True)
        helper.write_text('#!/bin/sh\nset -eu\ntest "$#" = 1 && test "$1" = --from-form || exit 1\n'
                          'test -z "$(cat)" || exit 2\necho review >> "$HOME/visits"\n')
        helper.chmod(0o700)
        self.start.write_text('<title>Public form</title><input name=email value=private>')
        script = r'''
          set -eu
          "$1" --size 650x360 "$2" & pid=$!
          trap 'kill "$pid" 2>/dev/null || :' EXIT
          for i in {1..100}; do
            win=$(xdotool search --all --onlyvisible --pid "$pid" --name '^Public form [|]' | head -1)
            test -n "$win" && break
            sleep .04
          done
          test ! -e "$HOME/visits"
          xdotool windowfocus "$win" key ctrl+l
          xdotool type 'https://example.org/not-committed'
          xdotool key ctrl+shift+j
          for i in {1..50}; do test -e "$HOME/visits" && break; sleep .04; done
          test -s "$HOME/visits"
          xdotool key --delay 120 ctrl+b
          xdotool mousemove --window "$win" 390 110 click 1
          for i in {1..50}; do test "$(wc -l < "$HOME/visits")" = 2 && break; sleep .04; done
          xdotool key ctrl+q
          wait "$pid"
          trap - EXIT
        '''
        env = dict(PATH=os.environ['PATH'], LC_ALL='C.UTF-8', TMPDIR=str(self.work),
                   HOME=str(self.work), SDL_VIDEODRIVER='x11', SDL_RENDER_DRIVER='software')
        result = subprocess.run(['xvfb-run', '-a', '-s', '-screen 0 1024x768x24 -nolisten tcp -extension GLX',
                                 'bash', '-c', script, 'browser-test', BROWSER, self.start],
                                cwd=self.work, env=env, capture_output=True, timeout=20)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual((self.work / 'visits').read_text(), 'review\nreview\n')

    def test_get_form_focus_encoding_history_and_submitter(self):
        self.start.write_text('''<title>Search</title>
          <form method="GeT" action="notes/results.html?old=1#birds">
            <input type=search name="a b" required>
            <input disabled name=ignored value=1><input readonly name=x value="1&amp;2">
            <button name=go value="Find it">Go</button><button name=other>Other</button>
          </form><input name=outside value=42>''')
        (self.site / 'notes/results.html').write_text('''<title>Results</title>
          <div style="height:500px"></div><p id=birds>Birds</p>''')
        initial = self.browse()
        field = next(n for n in initial['nodes'] if n['tag'] == 'input')
        button = next(n for n in initial['nodes'] if n['tag'] == 'button')
        focused = self.browse(click(field))
        self.assertEqual(focused['url'], '/index.html')
        self.assertEqual(focused['nodes'][focused['focus']]['tag'], 'input')
        self.assertIn('required', self.browse('tab', 'enter')['message'])
        prefix = '/notes/results.html?a+b=caf%C3%A9+%2B%2F%7E%F0%9F%90%A6&x=1%262'
        edit = ['tab', 'replace:café +/~🐦']
        self.assertEqual(self.browse(*edit, 'enter')['url'], prefix + '#birds')
        sent = [*edit, click(button)]
        for events in [sent, [*edit, 'tab', 'tab', 'enter'], [*sent, 'back', 'forward']]:
            with self.subTest(events=events):
                page = self.browse(*events, size='640x240')
                self.assertEqual(page['url'], prefix + '&go=Find+it#birds')
                self.assertGreater(page['scroll'], 0)
        self.assertEqual(self.browse(*sent, 'back')['title'], 'Search')

    def test_get_form_local_handler_and_default_action(self):
        self.start.write_text('''<form><input id=q name=q value=first>
            <button type=button onclick="document.title='Stay'">Stay</button>
            <button onclick="document.getElementById('q').value='new value'">Submit</button>
            </form>''')
        self.assertEqual(self.browse('tab', 'tab', 'enter')['title'], 'Stay')
        self.assertEqual(self.browse('open:?stale', 'shift-tab', 'enter')['url'],
                         '/index.html?q=new+value')

    def test_choices_labels_pixels_validation_and_submission(self):
        self.start.write_text('''<form action="notes/list.html">
          <p><input type=checkbox id=c name=seen required><label for=c>Observed</label></p>
          <p><label><input id=a type=radio name=species value=Bluebird required>Bluebird</label>
             <label><input id=b type=radio name=species value="Red Kite">Kite</label></p>
          <input type=checkbox name=extra disabled checked><button id=save>Save</button>
          </form>''')
        (self.site / 'notes/list.html').write_text('<title>Stored</title>')
        page, before = self.frame()
        controls = {n['id']: n for n in page['nodes'] if n['id']}
        labels = {d['text']: click(d) for d in page['draws'] if d['text']}
        send = click(controls['save'])
        self.assertEqual(controls['c']['box'][2:], [18, 18])
        self.assertFalse(controls['c']['checked'])
        self.assertIn('required', self.browse(send)['message'])
        seen = labels['Observed']
        updated, after = self.frame(seen)
        self.assertEqual(updated['nodes'][updated['focus']]['id'], 'c')
        self.assertTrue(updated['nodes'][updated['focus']]['checked'])
        x, y, w, h = controls['c']['box']
        area = (x+2, y+2, x+w-2, y+h-2)
        self.assertEqual(len(before.crop(area).getcolors()), 1)
        self.assertIn((34, 86, 199), [rgb for _, rgb in after.crop(area).getcolors()])
        self.assertIn('required', self.browse(seen, send)['message'])
        options = [seen, labels['Bluebird'], labels['Kite']]
        chosen = self.browse(*options, 'resize:360x320')
        self.assertEqual({n['id']: n['checked'] for n in chosen['nodes'] if 'checked' in n},
                         {'c': True, 'a': False, 'b': True, '': True})
        expected = '/notes/list.html?seen=on&species=Red+Kite'
        self.assertEqual(self.browse(*options, send)['url'], expected)
        keys = ['tab','enter','tab','tab','enter','tab','enter']
        self.assertEqual(self.browse(*keys)['url'], expected)
        self.assertIn('required', self.browse(*options, 'tab', 'shift-tab', seen, send)['message'])

    def test_radio_defaults_and_groups_do_not_cross_forms(self):
        self.start.write_text('''<form><input id=a type=radio name=color checked>
          <input id=b type=radio name=color checked><input id=c type=radio name=Color checked>
          <input type=radio id=d checked><input type=radio id=e checked></form>
          <form><input id=f type=radio name=color checked></form>''')
        def checked(*steps):
            return [n['id'] for n in self.browse(*steps)['nodes'] if n.get('checked')]
        self.assertEqual(checked(), list('bcdef'))
        self.assertEqual(checked('tab', 'enter', 'enter'), list('acdef'))
        self.assertEqual(checked('tab', 'enter', 'reload'), list('bcdef'))

    def test_local_results_search_params_history_and_text_only(self):
        self.start.write_text('''<form action="notes/list.html?old=1#result">
            <input name="bird name" required><input type=checkbox name=seen checked>
            <input type=radio name=color checked value="Red &amp; Blue">
            <button>Record</button></form>''')
        (self.site / 'notes/list.html').write_text('''<p id=result>waiting</p>
            <button id=read>Read again</button><script>
              const params = new URLSearchParams(window.location.search);
              const label = document.querySelector('#result');
              label.textContent = params.get('bird name') + ':' + params.get('color');
              document.title = location.search;
              document.querySelector('#read').addEventListener('click', () => {
                document.title = params.has('seen') + ':' + params.get('seen');
                label.textContent = params.get('bird name');
              });
            </script>''')
        sample = 'Héron + <b>翼</b> & = # %'
        steps = ['tab', 'replace:' + sample, 'enter']
        page = self.browse(*steps)
        search = ('?bird+name=H%C3%A9ron+%2B+%3Cb%3E%E7%BF%BC%3C%2Fb%3E+%26+%3D+%23+%25'
                  '&seen=on&color=Red+%26+Blue')
        self.assertEqual(page['url'], '/notes/list.html' + search + '#result')
        self.assertEqual((page['message'], page['title']), ('', search))
        self.assertIn(sample + ':Red & Blue', [n['text'] for n in page['nodes']])
        self.assertNotIn('b', [n['tag'] for n in page['nodes']])
        again = self.browse(*steps, 'back', 'forward', 'reload', 'tab', 'enter')
        self.assertEqual((again['message'], again['title']), ('', 'true:on'))
        self.assertIn(sample, [n['text'] for n in again['nodes']])
        self.assertEqual(self.browse(*steps, 'back')['url'], '/index.html')

    def test_local_query_decoding_subsets_and_short_circuit(self):
        self.start.write_text('''<script>
            const p = new URLSearchParams(document.location.search);
            document.title = p.get('x') + '|' + p.get('') + '|' + p.get('bare') + '|' +
              p.has('bare') + '|' + p.has('missing') + '|' + String(p.get('missing')) + '|' +
              (p.get('fallback') || 'default') + '|' + (false && missing.value || 2 + 3 * 4) +
              '|' + new URLSearchParams('q=ok').get('q');
            </script>''')
        steps = ['open:?&&%78=A%2bB+%23%3D%26=x&x=second&=blank&bare&fallback=#skip?x=bad']
        page = self.browse(*steps)
        self.assertEqual((page['message'], page['title']),
                         ('', 'A+B #=&=x|blank||true|false|null|default|14|ok'))
        for suffix, expected in [('?', 'null'), ('#?x=fragment', 'null'),
                                 ('?x=a%00b%ffc', 'a�b�c'), ('?x=%%4G%', '%%4G%'),
                                 ('?x=%f0%9F%90%A6', '🐦'), ('?x=%42%4', 'B%4')]:
            with self.subTest(suffix=suffix):
                page = self.browse('open:/index.html' + suffix)
                self.assertEqual(page['message'], '')
                self.assertEqual(page['title'].split('|')[0], expected)

    def test_get_form_refusals_do_not_navigate(self):
        for form, fields in [('method=post', ''), ('', '<input type=password>'),
                             ('', '<input type=file>'), ('', '<input name=token>'),
                             ('', '<input name=q autocomplete=current-password>'),
                             ('', '<input name=x formaction="other.html">'),
                             ('', '<input name=q value="' + '+' * 1400 + '">')]:
            with self.subTest(form=form, fields=fields[:48]):
                self.start.write_text(f'<form {form}>{fields}<input type=submit></form>')
                page = self.browse('shift-tab', 'enter')
                self.assertEqual(page['url'], '/index.html')
                self.assertIn('Cannot submit', page['message'])
        for action in ['https://example.invalid/', '../other.html', '//example.invalid']:
            with self.subTest(action=action):
                self.start.write_text(f'<form action="{action}"><input name=q value=hello></form>')
                page = self.browse('tab', 'enter')
                self.assertEqual(page['url'], '/index.html')
                self.assertIn('Blocked form', page['status'])

    def test_ignored_and_rejected_scripts(self):
        for source, diagnostic in [
            ("document.title='bad'; let x = ;", "syntax error"),
            ("document.getElementById('absent').textContent='bad'", "missing target"),
            ("document.title='bad';" + " " * 16384, "Script limit"),
        ]:
            with self.subTest(diagnostic=diagnostic):
                self.start.write_text(f'''<title>Untouched</title><p>Visible</p>
                    <script src="unused.js">document.title='external'</script>
                    <script type="application/json">document.title='data'</script>
                    <script>{source}</script>''')
                page = self.browse()
                self.assertIn(diagnostic, page["message"])
                self.assertEqual(page["title"], "Untouched")
                self.assertEqual(visible(page), "Visible")

    def test_malformed_html_and_utf8(self):
        self.start.write_bytes(b'\xef\xbb\xbf<title>One &amp; two</title><P>caf\xc3\xa9 &#169; &#x1f642; \xff'
                               b'<b>bold</i><p>next<!-- unfinished')
        page = self.browse()
        self.assertEqual(page["title"], "One & two")
        self.assertEqual(visible(page), "café © 🙂 \ufffd bold next")

    def test_resource_and_parser_limits(self):
        full = b"<p>ok</p><!--".ljust((1 << 20) - 3, b"x") + b"-->"
        self.start.write_bytes(full)
        self.assertEqual(visible(self.browse()), "ok")
        for data, error in [(full + b"x", "size limit"), (b"a\0b", "NUL"),
                            (b"<div>" * 256, "HTML limit"), (b"<br>" * 16384, "HTML limit")]:
            with self.subTest(length=len(data)):
                self.start.write_bytes(data)
                self.browse(error=error)


if __name__ == "__main__":
    unittest.main()
