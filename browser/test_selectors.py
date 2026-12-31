"""Exercise native CSS matching through the offline renderer and JSON dump."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
BROWSER = Path(os.getenv('FORM_BROWSER', HERE / 'out/form-browser')).resolve()


class SelectorTest(unittest.TestCase):
    def render(self, html, *actions, limited=False):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            path = Path(tmp).resolve() / 'index.html'
            path.write_text(html, encoding='utf-8')
            cmd = [BROWSER, '--size', '640x480', path, '--dump']
            for action in actions:
                cmd.extend(['--action', action])
            env = {k: v for k, v in os.environ.items() if k not in ('DISPLAY', 'WAYLAND_DISPLAY')}
            result = subprocess.run(cmd, cwd=tmp, env=env, stdin=subprocess.DEVNULL,
                                    capture_output=True, encoding='utf-8', timeout=10)
        if limited:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn('Stylesheet limit exceeded', result.stderr)
            self.assertFalse(result.stdout)
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        return {n['id']: n for n in json.loads(result.stdout)['nodes'] if n['id']}

    def test_attribute_names_values_and_quoted_delimiters(self):
        nodes = self.render(r'''<style>
            div {width:41px; height:18px; color:#102030}
            section[ DATA-Mode = Read I ] > div[flag][data-label='Hi, ] > {x}'] {width:137px}
            [flag=""] {height:26px}
            [title="He said \"yes\""] {color:#137ace}
            [missing=""], [title='he said "yes"'] {color:#ff0000}
            </style><section data-mode=READ>
            <div id=hit FLAG data-label='Hi, ] > {x}' title='He said &quot;yes&quot;'></div>
            <div id=miss flag=on data-label='hi, ] > {x}'></div>
            <div id=absent data-label='Hi, ] > {x}'></div></section>''')
        self.assertEqual(nodes['hit']['box'][2:], [137, 26])
        self.assertEqual(nodes['hit']['ink'], 0x137ACE)
        for key in ('miss', 'absent'):
            self.assertEqual(nodes[key]['box'][2:], [41, 18])
            self.assertEqual(nodes[key]['ink'], 0x102030)

    def test_tokens_language_and_substrings(self):
        nodes = self.render('''<style>
            div {width:50px; height:18px; color:#111111}
            [words~=Blue i][lang|=en I] {color:#2468ac}
            [path^='index' i][path$='.HTML' i][path*='aab' i] {width:117px}
            [path^=''], [path$=''], [path*=''], [words~=''], [words~='blue green'],
            [path^=index], [lang|=e] {height:90px}
            </style>
            <div id=hit words='red&#9;blue green' lang=EN-us path='Index/aaAb.html'></div>
            <div id=whole words=blue lang=en></div>
            <div id=partial words=bluer lang=en path='oIndex/aab.html'></div>
            <div id=wrong words=blue lang=eng path='Index/aab.html.more'></div>
            <div id=empty path='' words=''></div>''')
        self.assertEqual(set(nodes), {'hit', 'whole', 'partial', 'wrong', 'empty'})
        for key, node in nodes.items():
            self.assertEqual(node['ink'], 0x2468AC if key in ('hit', 'whole') else 0x111111, key)
            self.assertEqual(node['box'][2:], [117 if key == 'hit' else 50, 18], key)

    def test_siblings_empty_and_scripted_text(self):
        nodes = self.render('''<style>
            div {width:40px; height:12px; color:#444444; background:#123123}
            section > :first-child {width:75px}
            section > :last-child {height:24px}
            section > :only-child {color:#555555}
            div:EMPTY {background:#abcdef}
            </style>
            <section>before <div id=a><!--comment--></div> between
                <div id=b> </div><div id=c><span hidden></span></div> after</section>
            <section>before <div id=single>old</div> after</section>
            <section><span hidden></span><div id=hidden></div><i hidden></i></section>
            <script>document.getElementById('single').textContent = '';</script>''')
        for key, size in {'a': [75, 12], 'b': [40, 12], 'c': [40, 24],
                          'single': [75, 24], 'hidden': [40, 12]}.items():
            self.assertEqual(nodes[key]['box'][2:], size, key)
            self.assertEqual(nodes[key]['ink'], 0x555555 if key == 'single' else 0x444444, key)
            self.assertEqual(nodes[key]['fill'], 0x123123 if key in ('b', 'c') else 0xABCDEF, key)

    def test_of_type_counts_hidden_but_not_text_or_other_tags(self):
        nodes = self.render('''<style>
            div {width:40px; height:12px; color:#444444; background:#123123}
            section > :FIRST-OF-TYPE {width:75px}
            section > div:last-of-type {height:24px}
            section > :only-of-type {color:#555555}
            div:NOT( :first-of-type ) {background:#abcdef}
            </style>
            <section>before <i></i><DIV id=a></DIV> between <div id=b></div>
                <b></b><div id=c></div><i></i> after</section>
            <section><div-extra></div-extra><div id=single></div><div-extra></div-extra></section>
            <section><div hidden></div><div id=middle></div>
                <div style="display:none"></div></section>''')
        for key, size in {'a': [75, 12], 'b': [40, 12], 'c': [40, 24],
                          'single': [75, 24], 'middle': [40, 12]}.items():
            self.assertEqual(nodes[key]['box'][2:], size, key)
            self.assertEqual(nodes[key]['ink'], 0x555555 if key == 'single' else 0x444444, key)
            fill = 0x123123 if key in ('a', 'single') else 0xABCDEF
            self.assertEqual(nodes[key]['fill'], fill, key)

    def test_of_type_groups_descendant_retry_and_negation_rank(self):
        nodes = self.render('''<style>
            .item {width:40px; height:12px; color:#111111}
            main > section:first-of-type .item:last-of-type,
            aside:only-of-type > .item:first-of-type {width:91px}
            .item:not(:first-of-type):not(:last-of-type) {height:25px}
            .item:not(:last-of-type) {color:#123456}
            .item:first-of-type {color:#2468ac}
            </style><main><i></i><section><section>
            <div class=item id=a></div><i></i><div class=item id=b></div>
            <div class=item id=c></div><b></b></section></section>
            <section><div class=item id=d></div></section>
            <aside><b></b><div class=item id=e></div></aside></main>''')
        for key, size, color in [('a', [40, 12], 0x2468AC), ('b', [40, 25], 0x123456),
                                 ('c', [91, 12], 0x111111), ('d', [40, 12], 0x2468AC),
                                 ('e', [91, 12], 0x2468AC)]:
            self.assertEqual(nodes[key]['box'][2:], size, key)
            self.assertEqual(nodes[key]['ink'], color, key)

    def test_negated_dynamic_pseudos_still_watch_for_changes(self):
        page = '''<style>
            a {color:#123456; background:#111111}
            a:not(:focus) {color:#234567}
            a:not(:hover) {background:#222222}
            </style><a id=link href='next.html'>Open</a>'''
        link = self.render(page)['link']
        self.assertEqual((link['ink'], link['fill']), (0x234567, 0x222222))
        self.assertEqual(self.render(page, 'tab')['link']['ink'], 0x123456)
        x, y, w, h = link['box']
        self.assertEqual(self.render(page, f'hover:{x+w//2},{y+h//2}')['link']['fill'], 0x111111)

    def test_layered_where_and_unlayered_specificity(self):
        nodes = self.render('''<style>
            @layer foundation {
                :where(h1, h2, h3) {line-height:1.3; margin:0}
                #title {font-size:56px}
            }
            main > section:first-of-type h1 {font-size:40px; margin-bottom:8px}
            h2 {color:#012345}
            :where(#weak, :unsupported) {color:red; background:#def}
            :where(#weak) span {background:red}
            @media (max-width:640px) { :where(#weak) {height:42px} }
            </style><main><section><h1 id=title>Demo</h1>
            <h2 id=weak><span id=span>Test</span></h2></section></main>''')
        self.assertEqual(nodes['title']['box'], [0, 0, 640, 52])
        self.assertEqual(nodes['weak']['box'][1::2], [60, 42])
        self.assertEqual(nodes['weak']['ink'], 0x012345)
        self.assertEqual(nodes['weak']['fill'], 0xddeeff)
        self.assertNotEqual(nodes['span']['fill'], 0xff0000)

    def test_reopened_layer_order_and_importance(self):
        nodes = self.render('''<style>@layer a, b;
            @layer b {div {color:blue; background:blue!important; height:26px}}
            </style><style>
            @layer a {#demo {color:red; background:red!important; height:40px}}
            div {background:#000!important; height:12px}
            @layer {#inline {width:99px!important; height:90px}}
            </style><div id=demo></div><div id=inline style="width:43px!important;height:20px"></div>''')
        self.assertEqual(nodes['demo']['ink'], 0x0000ff)
        self.assertEqual(nodes['demo']['fill'], 0xff0000)
        self.assertEqual(nodes['demo']['box'][3], 12)
        self.assertEqual(nodes['inline']['box'][2:], [43, 20])
        self.render('<style>' + '@layer {}' * 64 + '</style><div></div>', limited=True)

    def test_links_controls_and_dynamic_states(self):
        page = '''<style>
            * {color:#123456}
            :link {color:#123abc}
            :enabled {color:#008800}
            :disabled {color:#880000}
            a[href]:link:focus {color:#567890}
            section:hover > a[href]:link {background:#12ab34}
            </style><section><a id=link href='next.html'>Open</a><a id=plain>Plain</a></section>
            <input id=on><button id=off disabled=false>Off</button>
            <div id=neither href='fake' disabled>Other</div>'''
        nodes = self.render(page)
        for key, color in {'link': 0x123ABC, 'plain': 0x123456, 'on': 0x008800,
                           'off': 0x880000, 'neither': 0x123456}.items():
            self.assertEqual(nodes[key]['ink'], color, key)
        self.assertEqual(self.render(page, 'tab')['link']['ink'], 0x567890)
        x, y, w, h = nodes['link']['box']
        hovered = self.render(page, f'hover:{x+w//2},{y+h//2}')
        self.assertEqual(hovered['link']['fill'], 0x12AB34)

    def test_live_checked_is_distinct_from_initial_attribute(self):
        page = '''<style>
            input {color:#112233; background:#ffffff}
            input[checked] {color:#567890}
            input:checked {background:#125634}
            input:checked:focus {background:#345612}
            </style><input id=c type=checkbox checked><input id=x type=radio name=r checked>
            <input id=y type=radio name=r><input id=z checked>'''
        initial = self.render(page)
        self.assertEqual([initial[k]['fill'] for k in 'cxyz'],
                         [0x125634, 0x125634, 0xffffff, 0xffffff])
        after = self.render(page, 'tab', 'enter', 'tab', 'tab', 'enter', 'resize:360x380')
        self.assertEqual([after[k]['ink'] for k in 'cxyz'],
                         [0x567890, 0x567890, 0x112233, 0x567890])
        self.assertEqual([after[k]['fill'] for k in 'cxyz'],
                         [0xffffff, 0xffffff, 0x345612, 0xffffff])

    def test_specificity_and_retrying_a_parent_chain(self):
        node = self.render('''<style>
            #chosen {color:#123456}
            section[zone] > [panel] [tag]:only-child {width:142px; color:#ff0000}
            .item {background:#111111}
            [tag] {background:#222222; height:21px}
            :last-child {height:24px}
            div {background:#333333}
            </style><section zone><div panel><div><div panel>
            <div id=chosen tag class=item></div></div></div></div></section>''')['chosen']
        self.assertEqual(node['ink'], 0x123456)
        self.assertEqual(node['fill'], 0x222222)
        self.assertEqual(node['box'][2:], [142, 24])

    def test_malformed_and_overlong_selectors_do_not_apply(self):
        bad = ['[]', '[=x]', '[a=]', '[a!=x]', '[a~ =x]', '[a=x ii]', '[a=x z]',
               '[a=x]extra', '[a=x', '[a=x, div', '[digit=1]', '[a="x" junk]', ':first-child(x)',
               ':first-of-type(x)', ':nth-of-type(1)', ':not', ':not()', ':not(div)',
               ':not(:unknown)', ':not(:not)', ':not(:not(:first-of-type))', ':not(:focus, div)',
               ':not(:focus:hover)', ':not (:focus)', ':not(:focus)extra', ':not(:focus)' * 33,
               ':unknown', '[a]' * 33, '[long="' + 'x' * 129 + '"]']
        css = ''.join(selector + '{height:90px!important}' for selector in bad)
        css += '[a]' * 32 + '{height:25px}'
        css += ':not(:focus)' * 32 + '{background:#123456}'
        css += '[ok="' + 'y' * 128 + '"]{width:109px}'
        node = self.render('<style>' + css + '</style><div id=target a=x digit=1 long="' + 'x' * 129 +
                           '" ok="' + 'y' * 128 + '"></div>')['target']
        self.assertEqual(node['box'][2:], [109, 25])
        self.assertEqual(node['fill'], 0x123456)

    def test_of_type_charges_common_tag_prefixes(self):
        # The same 80,200 sibling visits. Only the longer names exceed 8 MiB.
        for length, limited in [(90, False), (110, True)]:
            prefix = 'x' * length
            siblings = ''.join(f'<{prefix}{i}></{prefix}{i}>' for i in range(400))
            self.render('<style>:first-of-type {color:red}</style><main>' + siblings + '</main>',
                        limited=limited)

    def test_lists_share_a_rule_but_only_matches_contribute_rank(self):
        page = ('<style>body{margin:0} div, #chosen, .weak {color:#123456}'
                '.strong {color:#abcdef}'
                '@media (max-width:440px) {' + 'div, section {height:23px}' * 260 + '}'
                '</style><div id=chosen class=strong></div><div id=other class="weak strong"></div>')
        nodes = self.render(page, 'resize:360x640')
        self.assertEqual(nodes['chosen']['ink'], 0x123456)
        self.assertEqual(nodes['other']['ink'], 0xabcdef)
        self.assertEqual(nodes['other']['box'], [0, 23, 360, 23])

    def test_work_and_rule_limits(self):
        # Count failed substring attempts, repeated reads on an ancestor and
        # text siblings skipped per candidate, not only successful matches.
        value = 'a' * 100000
        self.render('<style>[data-v*="' + 'a' * 100 + 'b"]{color:red}</style>'
                    '<div data-v="' + value + '"></div>', limited=True)
        self.render('<style>[data-v$="z"] p {color:red}</style><main data-v="' + value +
                    '">' + '<p>item</p>' * 90 + '</main>', limited=True)
        self.render('<style>:first-child {color:red}</style><main>' + 'x<!---->' * 3000 +
                    '<div></div>' * 3000 + '</main>', limited=True)
        self.render('<style>' + '[data-v]{color:red}' * 513 + '</style>', limited=True)


if __name__ == '__main__':
    unittest.main()
