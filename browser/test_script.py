"""Local-only script acceptance through the native browser and real UI events."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()


def browse(html, *actions):
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
        page = Path(directory) / 'page.html'
        page.write_text(html, encoding='utf-8')
        cmd = [BROWSER, '--dump', '--size', '640x480', page]
        for event in actions:
            cmd.extend(['--action', event])
        return json.loads(subprocess.check_output(cmd, timeout=10))


def node(page, key):
    return next(n for n in page['nodes'] if n['id'] == key)


class ScriptTest(unittest.TestCase):
    def test_first_attached_element_and_token_boundaries(self):
        page = browse('''
            <div id=old><b class=Item>detached</b></div>
            <i class="Itemized item NotItem">wrong</i>
            <b class="lead\tItem  tail">first</b><b class=Item>second</b>
            <script>
              document.querySelector('#old').textContent = 'new';
              const name = 'It' + 'em';
              document.title = document.querySelector('.' + name).textContent;
              document.querySelector('B').textContent = 'changed';
              document.title += ':' + document.querySelector('.Item').textContent;
            </script>''')
        self.assertEqual(page['message'], '')
        self.assertEqual(page['title'], 'first:changed')

    def test_existing_attribute_literal_id_and_hidden_element(self):
        page = browse('''<p hidden id="a:b" class="old">hidden</p>
            <p class="old">shown</p><script>
              const first = document.querySelector('#a:b');
              first.className = 'blue-bird';
              const next = document.querySelector('.old');
              document.title = document.querySelector('.blue-bird').textContent + next.textContent;
              first.className = '';
              document.title += ':' + document.getElementById('a:b').className;
            </script>''')
        self.assertEqual((page['message'], page['title']), ('', 'hiddenshown:'))

    def test_new_class_attribute_and_click_restyle(self):
        html = '''
            <style>.card {color:#112233} .on {color:#336699; width:160px}</style>
            <button id=go>Try</button><p id=target>start</p>
            <script>
              const panel = document.querySelector('p');
              const empty = panel.className;
              panel.className = 'card';
              panel.className += ' old old';
              const before = panel.className;
              panel.classList.remove('old');
              panel.classList.add('card');
              document.title = empty + ':' + before + ':' + panel.className;
              document.querySelector('#go').addEventListener('click', () => {
                panel.classList.toggle('on');
                document.querySelector('.card').textContent = panel.className;
              });
            </script>'''
        initial = browse(html)
        self.assertEqual(initial['message'], '')
        self.assertEqual(initial['title'], ':card old old:card')
        self.assertEqual(node(initial, 'target')['ink'], 0x112233)
        x, y, w, h = node(initial, 'go')['box']
        click = f'click:{x + w // 2},{y + h // 2}'
        on = browse(html, click)
        self.assertEqual(on['message'], '')
        self.assertEqual(node(on, 'target')['ink'], 0x336699)
        self.assertEqual(node(on, 'target')['box'][2], 160)
        self.assertIn('card on', [d['text'] for d in on['draws']])
        off = browse(html, click, 'enter')
        self.assertEqual(node(off, 'target')['ink'], 0x112233)
        self.assertIn('card', [d['text'] for d in off['draws']])

    def test_order_inline_property_and_listeners_across_scripts(self):
        page = browse('''
            <title>T</title><button id=a onclick="document.title += 'I'">A</button>
            <button id=b class=prop>B</button>
            <script>
              const a = document.querySelector('button');
              const b = document.getElementById('b');
              let count = 0;
              a.addEventListener('click', () => { let x = 'A'; count++; document.title += x + count; });
              b.addEventListener('click', () => { document.title += 'B'; });
              b.onclick = () => { document.title += 'replaced'; };
            </script>
            <script>
              a.addEventListener("click", () => { let x = '!'; document.title += x; });
              b.addEventListener('click', () => { document.title += 'C'; });
              b.onclick = function () { document.title += this.className; };
            </script>''', 'tab', 'enter', 'enter', 'tab', 'enter')
        self.assertEqual(page['message'], '')
        self.assertEqual(page['title'], 'TIA1!IA2!BpropC')

    def test_inline_override_keeps_position_and_input_button_dispatches(self):
        page = browse('''
            <title>T</title><span onclick="document.title='old'">Run</span>
            <input type=button value=More>
            <script>
              const target = document.querySelector('span');
              target.addEventListener('click', () => { document.title += '2'; });
              target.onclick = () => { document.title += '1'; };
              document.querySelector('input').addEventListener('click', function () {
                this.classList.add('ok'); document.title += this.className;
              });
            </script>''', 'tab', 'enter', 'tab', 'enter')
        self.assertEqual(page['message'], '')
        self.assertEqual(page['title'], 'T12ok')

    def test_live_choice_property_and_listener_order(self):
        html = '''<style>
            input:checked {color:#123abc}
            [class~=active] {background:#bcde12}
            </style><input id=c type=checkbox><input id=a type=radio name=r checked>
            <input id=b type=radio name=r value=Forest>
            <script>
              const c = document.querySelector('#c');
              const a = document.querySelector('#a');
              const b = document.querySelector('#b');
              c.addEventListener('click', function () {
                document.title = this.value + ':' + this.checked;
                b.checked = !!this.checked;
                a.checked = !b.checked;
                this.classList.toggle('active');
              });
              c.addEventListener('click', () => {
                document.title += ':' + a.checked + ':' + Number(b.checked) + ':' + b.value;
              });
            </script>'''
        for actions, title, checked in [(['tab', 'enter'], 'on:true:false:1:Forest', 'cb'),
                                        (['tab', 'enter', 'enter'], 'on:false:true:0:Forest', 'a')]:
            page = browse(html, *actions)
            self.assertEqual((page['message'], page['title']), ('', title))
            for key in 'cab':
                self.assertEqual(node(page, key)['checked'], key in checked)
                self.assertEqual(node(page, key)['ink'] == 0x123abc, key in checked)
            self.assertEqual(node(page, 'c')['fill'] == 0xbcde12, 'c' in checked)

    def test_unchecking_radio_with_script_revalidates_required_group(self):
        page = browse('''<form action=missing.html>
            <input type=radio name=color required id=a><input type=radio name=color id=b>
            <button>Save</button></form><script>
              const b = document.querySelector('#b');
              b.checked = true;
              document.querySelector('#a').checked = false;
              document.title = String(b.checked);
              document.querySelector('button').onclick = () => { b.checked = false; };
            </script>''', 'tab', 'tab', 'tab', 'enter')
        self.assertIn('required', page['message'])
        self.assertEqual(page['title'], 'true')
        self.assertFalse(node(page, 'b')['checked'])

    def test_runtime_failure_keeps_later_listener_but_blocks_submit(self):
        page = browse('''<title>T</title><form action="missing.html"><button>B</button></form>
            <script>
              const b = document.querySelector('button');
              b.addEventListener('click', () => { document.querySelector('.missing').className = 'x'; });
              b.addEventListener('click', () => { document.title += 'next'; });
            </script>''', 'tab', 'enter')
        self.assertEqual(page['message'], 'Script: invalid operation or missing target')
        self.assertEqual(page['title'], 'Tnext')

    def test_unsupported_syntax_rejects_whole_script(self):
        for statement in ["b.addEventListener('change', () => {})",
                          "b.addEventListener('click', () => {}, 1)",
                          "b.addEventListener('click', () => { this.className = 'x'; })",
                          "b.addEventListener('click', () => { b.onclick = () => {}; })",
                          "b.addEventListener('click', () => { unknown(); })",
                          "b.classList.add('one', 'two')", "let x = b.classList.toggle('x')"]:
            with self.subTest(statement=statement):
                page = browse(f'''<title>kept</title><button>B</button><script>
                    const b = document.querySelector('button');
                    document.title = 'changed'; {statement};</script>''')
                self.assertEqual(page['message'], 'Unsupported script or syntax error')
                self.assertEqual(page['title'], 'kept')

    def test_search_is_read_only_and_query_objects_survive_handlers(self):
        html = '''<button id=set>Set</button><button id=get>Read</button><script>
            let params = new URLSearchParams();
            document.title = String(params.get('a'));
            document.querySelector('#set').onclick = () => {
              params = new URLSearchParams('a=' + (2 + 1) + '&b=kept');
            };
            document.querySelector('#get').onclick = () => {
              document.title += ':' + params.get('b') + ':' + params.get('a');
            };
            </script>'''
        page = browse(html, 'tab', 'enter', 'tab', 'enter', 'enter')
        self.assertEqual((page['message'], page['title']), ('', 'null:kept:3:kept:3'))
        for statement in ["location.search = '?not-allowed'", 'document.title = location.href',
                          'document.title = window.location.pathname', 'new Other()',
                          "p.set('k','v')", 'p.get()', "p.has('a', 'b')", 'document.title = 0 | 2']:
            with self.subTest(statement=statement):
                page = browse(f'''<title>kept</title><script>
                    const p = new URLSearchParams(location.search);
                    document.title = 'changed'; {statement};</script>''')
                self.assertEqual(page['message'], 'Unsupported script or syntax error')
                self.assertEqual(page['title'], 'kept')

    def test_query_lookups_are_bounded_and_short_circuit(self):
        prefix = "<script>const p=new URLSearchParams('k=" + 'x'*8000 + "');"
        page = browse(prefix + "document.title = 'yes' || p.get('k');" * 24 + '</script>')
        self.assertEqual((page['message'], page['title']), ('', 'yes'))
        page = browse(prefix + "document.title = p.has('k');" * 24 + '</script>')
        self.assertEqual(page['message'], 'Script limit exceeded')

    def test_invalid_targets_and_tokens_stop_execution(self):
        for statement in ["document.querySelector('p.red').className = 'new'",
                          "document.querySelector('.red blue').className = 'new'",
                          "document.querySelector('a').addEventListener('click', () => {})",
                          "p.addEventListener('click', () => {})", "p.classList.add('')",
                          "p.classList.toggle('red blue')"]:
            with self.subTest(statement=statement):
                page = browse(f'''<title>kept</title><p class="red blue">P</p>
                    <a href="#p" onclick="document.title='old'">A</a><script>
                    const p = document.querySelector('.red');
                    {statement}; document.title = 'changed';</script>''')
                self.assertEqual(page['message'], 'Script: invalid operation or missing target')
                self.assertEqual(page['title'], 'kept')

    def test_class_limits_do_not_publish_partial_updates(self):
        for initial, token in [('x' * 8192, 'extra'), ('start', 'a' * 129)]:
            with self.subTest(initial=len(initial), token=len(token)):
                html = f'''<button onclick="document.title = p.className">Read</button><p>text</p>
                    <script>const p = document.querySelector('p');
                    p.className = '{initial}'; p.classList.add('{token}');</script>'''
                self.assertEqual(browse(html)['message'], 'Script limit exceeded')
                self.assertEqual(browse(html, 'tab', 'enter')['title'], initial)

    def test_listener_table_capacity_and_shared_click_budget(self):
        prefix = "<button>B</button><script>let n=0; const b=document.querySelector('button');"
        listener = "b.addEventListener('click', () => {n++; document.title=n;});"
        page = browse(prefix + listener * 64 + '</script>', 'tab', 'enter')
        self.assertEqual((page['message'], page['title']), ('', '64'))
        page = browse(prefix + listener * 65 + '</script>')
        self.assertEqual(page['message'], 'Script limit exceeded')
        # Each handler alone fits. Together they exceed the click's DOM fuel.
        prefix += "b.className='" + 'x' * 8000 + "';"
        listener = "b.addEventListener('click', () => {let x=b.className; n++; document.title=n;});"
        page = browse(prefix + listener * 17 + '</script>', 'tab', 'enter')
        self.assertEqual((page['message'], page['title']), ('Script limit exceeded', '16'))


if __name__ == '__main__':
    unittest.main()
