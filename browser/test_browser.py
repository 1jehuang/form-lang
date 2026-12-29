"""Offline CLI acceptance tests. Build first with python3 -B browser/build.py."""

import ast
import json
import os
from pathlib import Path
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

    def browse(self, *events, size="640x640", png=None, error=None):
        cmd = [BROWSER, "--size", size, self.start, "--dump"]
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
        self.assertIn("form --check /double.form", visible(tools))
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
