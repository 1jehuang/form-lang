"""Offline renderer acceptance tests for scoped CSS values and var()."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from PIL import Image


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()


class VariableTest(unittest.TestCase):
    def render(self, css, body, *actions, snapshot=False, limited=False):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            root = Path(tmp).resolve()
            path = root / 'index.html'
            path.write_text('<html><head><link rel=stylesheet href=site.css></head>'
                            '<body id=body>' + body + '</body></html>', encoding='utf-8')
            (root / 'site.css').write_text(css, encoding='utf-8')
            cmd = [BROWSER, '--size', '640x480', path, '--dump']
            if snapshot:
                cmd.extend(['--snapshot', root / 'frame.png'])
            for action in actions:
                cmd.extend(['--action', action])
            env = {k: v for k, v in os.environ.items() if k not in ('DISPLAY', 'WAYLAND_DISPLAY')}
            result = subprocess.run(cmd, cwd=root, env=env, stdin=subprocess.DEVNULL,
                                    capture_output=True, encoding='utf-8', timeout=10)
            if limited:
                self.assertEqual(result.returncode, 1, result.stderr)
                self.assertIn('Stylesheet limit exceeded', result.stderr)
                self.assertFalse(result.stdout)
                return
            self.assertEqual(result.returncode, 0, result.stderr)
            nodes = {n['id']: n for n in json.loads(result.stdout)['nodes'] if n['id']}
            if snapshot:
                with Image.open(root / 'frame.png') as image:
                    return nodes, image.convert('RGB')
            return nodes

    def test_theme_shorthands_and_heading(self):
        css = '''
            :root {--ink:#111; --muted:#666; --rule:#ccc; --wash:#f4f4f4;
                   --bg:#fff; --radius:8px; --radius-control:10px}
            body {color:var(--ink); background:var(--bg)}
            h2 {font-size:2.25rem}
            .muted {color:var(--muted)}
            .panel {width:96px; height:26px; border:1px solid var(--rule);
                    border-radius:var(--radius); background:var(--wash)}
            #control {border-radius:var(--radius-control)}
        '''
        page = ('<h2 id=heading>Title</h2><div class=muted id=note>Info</div>'
                '<div class=panel id=panel></div><div class=panel id=control></div>')
        nodes, image = self.render(css, page, snapshot=True)
        self.assertEqual(nodes['body']['fill'], 0xffffff)
        self.assertEqual(nodes['heading']['ink'], 0x111111)
        self.assertEqual(nodes['heading']['font'], 36)
        self.assertEqual(nodes['note']['ink'], 0x666666)
        for ident in ('panel', 'control'):
            x, y, w, h = nodes[ident]['box']
            self.assertEqual((w, h), (98, 28))
            self.assertEqual(image.getpixel((x, y)), (255, 255, 255))
            self.assertEqual(image.getpixel((x + 20, y)), (204, 204, 204))
            self.assertEqual(image.getpixel((x + 20, y + 5)), (244, 244, 244))
        literal = css.replace('var(--radius)', '8px').replace('var(--radius-control)', '10px')
        _, reference = self.render(literal, page, snapshot=True)
        self.assertEqual(image.tobytes(), reference.tobytes())

    def test_scope_order_case_and_priority(self):
        nodes = self.render('''
            :root {--Ink:#123!important; --ink:#456; --alias:var(--Ink)}
            div {color:var(--Ink); background:VAR( --ink )}
            #one {--Ink:#789; --ink:#abc!important}
            .dim {--Ink:#999; --ink:#eee!important}
            #one {--Ink:#aaa}
            #two {background:var(--alias); color:var(--Ink, #fff); color:#345}
            #three {color:red; color:var(--Ink)!important; --Ink:#888!important}
            #four {color:var(--INK, #abc)}
        ''', '''<section style="--Ink:#333">
            <div id=one class=dim style="--ink:#567"></div>
            <div id=two></div>
            <div id=three style="color:#777;--Ink:#def!important"></div>
            <div id=four></div><div id=five style="--Ink:inherit; --ink:unset"></div>
            <div id=six style="--Ink:initial; color:var(--Ink, #999)"></div>
            </section><div id=sibling></div>''')
        for key, ink, fill in [('one', 0xaaaaaa, 0xaabbcc), ('two', 0x334455, 0x112233),
                               ('three', 0xddeeff, 0x445566), ('four', 0xaabbcc, 0x445566),
                               ('five', 0x333333, 0x445566), ('six', 0x999999, 0x445566),
                               ('sibling', 0x112233, 0x445566)]:
            self.assertEqual((nodes[key]['ink'], nodes[key]['fill']), (ink, fill), key)

    def test_substitution_invalid_and_fallback(self):
        nodes = self.render('''
            :root {--width:41px; --height:17px; --a:var(--b); --b:var(--a, red);
                   --self:var(--self, blue); --ok:var(--a, #456)}
            div {color:#123; background:#abc; width:var(--width); height:var(--height)}
            #nested {color:var(--missing, var(--ok)); background:var(--self, rgb(4, 5, 6));
                     padding:var(--pad, 2px) var(--pad-x, 4px)}
            #cycle {color:var(--a); background:var(--b)}
            #bad {color:var(not-a-name, red); background:var(--missing); --width:bogus;
                  width:26px; width:var(--width, 10px)}
        ''', '<div id=nested></div><div id=cycle></div><div id=bad></div>')
        self.assertEqual(nodes['nested']['ink'], 0x445566)
        self.assertEqual(nodes['nested']['fill'], 0x040506)
        self.assertEqual(nodes['nested']['box'][2:], [49, 21])
        for key in ('cycle', 'bad'):
            self.assertEqual(nodes[key]['ink'], 0x112233)
            self.assertEqual(nodes[key]['fill'], 0xaabbcc)
        self.assertEqual(nodes['bad']['box'][2:], [26, 17])

    def test_recompute_after_focus_and_resize(self):
        css = '''button {--ink:#123; color:var(--ink); background:var(--bg, #abc)}
                 button:focus {--ink:#456}
                 @media (max-width:500px) {body {--bg:#def}}'''
        body = '<button id=button>Go</button>'
        before = self.render(css, body)['button']
        after = self.render(css, body, 'tab', 'resize:360x380')['button']
        self.assertEqual((before['ink'], before['fill']), (0x112233, 0xaabbcc))
        self.assertEqual((after['ink'], after['fill']), (0x445566, 0xddeeff))

    def test_bounds_reclamation_and_work(self):
        name = '--' + 'a' * 126
        css = f':root {{{name}:#789; {name}x:red; --too-long:{"x" * 512}}}'
        css += f'''div {{--alias:var({name}); color:var(--alias); background:var(--too-long, #111);
                        background:var({name}x, red)}}'''
        # Keeping each sibling's expansion in the 1 MiB rule arena would fail.
        nodes = self.render(css, '<div></div>' * 3000 + '<div id=last></div>')
        self.assertEqual((nodes['last']['ink'], nodes['last']['fill']), (0x778899, 0x111111))
        deep = 'var(--none, ' * 20 + 'red' + ')' * 20
        css = f'''div {{--big:{'a' * 256}; --double:var(--big)var(--big); --deep:{deep};
                        color:var(--double, #123); background:var(--deep, #abc)}}'''
        node = self.render(css, '<div id=sizes></div>')['sizes']
        self.assertEqual((node['ink'], node['fill']), (0x112233, 0xaabbcc))
        # Repeated substitution work is charged even if csProperty rejects the value.
        self.render(':root {--v:' + 'x' * 480 + '} div {color:var(--v); background:var(--v)}',
                    '<div></div>' * 10000, limited=True)


if __name__ == '__main__':
    unittest.main()
