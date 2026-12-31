"""Checked browser over TLS with no DNS or TCP. Requires openssl and Pillow."""

from contextlib import ExitStack
from http.client import parse_headers
from io import BytesIO
import json
import os
from pathlib import Path
import socket
import ssl
import subprocess
import tempfile
import unittest

from PIL import Image

if __package__:
    from . import build
    from .test_agent import item, ref, reply
    from .test_mobile import read_frame
else:
    import build
    from test_agent import item, ref, reply
    from test_mobile import read_frame


ORIGIN = 'https://reader.test'


def response(body, media='text/html; charset=utf-8'):
    if isinstance(body, str):
        body = body.encode()
    return (f'HTTP/1.1 200 OK\r\nContent-Type: {media}\r\nContent-Length: {len(body)}\r\n'
            'Connection: close\r\n\r\n').encode() + body


def redirect(location):
    return (f'HTTP/1.1 302 Found\r\nLocation: {location}\r\nSet-Cookie: ignored=yes\r\n'
            'Content-Length: 3\r\nConnection: close\r\n\r\nold').encode()


class HttpsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name).resolve()
        cls.browser = cls.work / 'browser'
        build.link(cls.work, cls.browser, (build.HERE / 'tests/https_fixture.c',
                                           '-Wl,--wrap=curl_easy_perform'))
        for name in ('reader.test', 'other.test'):
            subprocess.run(['openssl', 'req', '-x509', '-newkey', 'ec', '-pkeyopt',
                            'ec_paramgen_curve:prime256v1', '-nodes', '-days', '1',
                            '-subj', f'/CN={name}', '-addext', f'subjectAltName=DNS:{name}',
                            '-out', name + '.crt', '-keyout', name + '.key'],
                           cwd=cls.work, check=True, stderr=subprocess.PIPE)

    def serve(self, context, server, path, reply):
        server.settimeout(5)
        try:
            with context.wrap_socket(server, server_side=True) as tls:
                if reply is None:  # Certificate rejected before any HTTP bytes.
                    self.assertEqual(tls.recv(1), b'')
                    return
                with tls.makefile('rb') as stream:
                    self.assertEqual(stream.readline(), f'GET {path} HTTP/1.1\r\n'.encode())
                    headers = parse_headers(stream)
                self.assertEqual(headers['Host'], 'reader.test')
                self.assertEqual(headers['User-Agent'], 'FormBrowser/experimental (+https://jcode.sh/form-lang)')
                self.assertNotIn('Cookie', headers)
                self.assertNotIn('Authorization', headers)
                tls.sendall(reply)
        except (ssl.SSLError, ConnectionError):
            # TLS backends can report a fatal alert or simply close the socket.
            if reply is not None:
                raise

    def browse(self, exchanges, *events, png=None, error=None, cert='reader.test', ca='reader.test',
               plan=False):
        cmd = [self.browser, ORIGIN + exchanges[0][0]]
        cmd.extend(['--form-plan'] if plan else ['--dump', '--size', '640x480'])
        for event in events:
            cmd.extend(['--action', event])
        if png:
            cmd.extend(['--snapshot', png])
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.work / (cert + '.crt'), self.work / (cert + '.key'))
        # One private socketpair per expected request. No listener or server thread.
        with ExitStack() as stack:
            pairs = [tuple(stack.enter_context(s) for s in socket.socketpair()) for _ in exchanges]
            fds = [client.fileno() for client, _ in pairs]
            env = dict(os.environ, HTTPS_FIXTURE_FDS=' '.join(map(str, fds)),
                       HTTPS_FIXTURE_CA=str(self.work / (ca + '.crt')))
            with subprocess.Popen(cmd, cwd=self.work, env=env, pass_fds=fds, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as proc:
                try:
                    for client, _ in pairs:
                        client.close()
                    for (_, server), (path, reply) in zip(pairs, exchanges):
                        self.serve(context, server, path, reply)
                    out, err = proc.communicate(timeout=10)
                finally:
                    if proc.poll() is None:
                        proc.kill()
        if error is not None:
            self.assertEqual(proc.returncode, 1, err)
            if error:
                self.assertIn(error, err)
            else:
                self.assertFalse(err)
            self.assertFalse(out)
            return
        self.assertEqual(proc.returncode, 0, err)
        return json.loads(out)

    def test_form_plan_only_visits_requested_document(self):
        html = response('<title>private</title><form action="/send" method=post>'
                        '<input name=email value=private required></form>')
        plan = self.browse([('/contact', html)], plan=True)
        self.assertNotIn('private', json.dumps(plan))
        self.assertEqual(plan['fields'], [dict(input=0, kind='email', by='name', token='email',
                                               post=True, required=True)])
        self.browse([('/contact', redirect('/other')), ('/other', html)], plan=True, error='')

    def test_mobile_uses_isolated_web_renderer_and_public_url_checks(self):
        (self.work / 'pages').mkdir(exist_ok=True)
        (self.work / 'pages/index.html').write_text('<title>Start</title>')
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.work / 'reader.test.crt', self.work / 'reader.test.key')
        client, server = socket.socketpair()
        env = dict(os.environ, HTTPS_FIXTURE_FDS=str(client.fileno()),
                   HTTPS_FIXTURE_CA=str(self.work / 'reader.test.crt'))
        with client, server, subprocess.Popen([self.browser, '--mobile'], cwd=self.work, env=env,
                pass_fds=[client.fileno()], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
            client.close()
            p.stdin.write(b'start:320x400 https://reader.test/page\n')
            p.stdin.flush()
            self.serve(context, server, '/page', response('''<title>Public</title>
                <script>document.title='Executed'</script>
                <link rel="stylesheet" href="https://other.test/theme.css">
                <a href="file:///private.html">No local files</a>'''))
            out, _ = p.communicate(b'0 open:https://user@reader.test/\n', timeout=10)
        self.assertEqual(p.returncode, 0)
        stream = BytesIO(out)
        page, failed = read_frame(stream), read_frame(stream)
        self.assertEqual((page['url'], page['title']), (ORIGIN + '/page', 'Public'))
        self.assertIn('Some styles unavailable', page['status'])
        self.assertEqual((failed['url'], failed['flags']), (page['url'], 8))
        self.assertEqual(failed['pixels'].tobytes(), page['pixels'].tobytes())

    def test_agent_reports_http_failure_without_committing_or_disclosing_body(self):
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.work / 'reader.test.crt', self.work / 'reader.test.key')
        home = self.work / 'home.html'
        home.write_text('<title>Keep</title>')
        for initial, code in ((True, 403), (False, 404)):
            client, server = socket.socketpair()
            env = dict(os.environ, HTTPS_FIXTURE_FDS=str(client.fileno()),
                       HTTPS_FIXTURE_CA=str(self.work / 'reader.test.crt'))
            url = ORIGIN + '/unavailable'
            cmd = [self.browser, '--agent', '--online', url if initial else home]
            with client, server, subprocess.Popen(cmd, cwd=self.work, env=env, pass_fds=[client.fileno()],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
                try:
                    client.close()
                    if not initial:
                        p.stdin.write(('open:' + url + '\nback\n').encode())
                        p.stdin.flush()
                    body = response('not-visible-body').replace(b'200 OK', f'{code} not-visible-reason'.encode())
                    self.serve(context, server, '/unavailable', body)
                    out, _ = p.communicate(timeout=10)
                finally:
                    if p.poll() is None:
                        p.kill()
            self.assertEqual(p.returncode, int(initial))
            self.assertNotIn(b'not-visible', out)
            states = [json.loads(line) for line in out.splitlines()]
            failed = states[0 if initial else 1]
            self.assertEqual((failed['error'], failed['http_status']), ('navigation_failed', code))
            self.assertEqual(failed['revision'], 0 if initial else 1)
            if not initial:
                self.assertEqual(failed['title'], 'Keep')
                self.assertNotIn('http_status', states[2])

    def test_agent_one_shot_get_and_no_replay(self):
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.load_cert_chain(self.work / 'reader.test.crt', self.work / 'reader.test.key')
        page = '''<title>Public</title><script>document.title='Executed'</script>
            <nav><button type=button aria-expanded=false aria-controls=links
               onclick="document.title='Clicked'">Menu</button><div id=links>
               <a href="/item">Item</a></div></nav>
            <form action="https://other.test/submit"><button>Blocked</button></form>
            <form action="/find"><input type=search name=q placeholder=Term><button>Find</button></form>'''
        with ExitStack() as stack:
            # The fixture exits 99 on any unplanned fetch, even of an optional asset.
            pairs = [tuple(stack.enter_context(s) for s in socket.socketpair()) for _ in range(2)]
            fds = [client.fileno() for client, _ in pairs]
            env = dict(os.environ, HTTPS_FIXTURE_FDS=' '.join(map(str, fds)),
                       HTTPS_FIXTURE_CA=str(self.work / 'reader.test.crt'))
            with subprocess.Popen([self.browser, '--agent', ORIGIN + '/start'], cwd=self.work,
                    env=env, pass_fds=fds, stdin=subprocess.PIPE, stdout=subprocess.PIPE) as p:
                try:
                    for client, _ in pairs:
                        client.close()
                    self.serve(context, pairs[0][1], '/start', response(page))
                    state = reply(p)
                    self.assertFalse(item(state, 'Menu')['expanded'])
                    self.assertNotIn('Item', state['text'])
                    state = reply(p, 'click ' + ref(state, 'Menu'))
                    self.assertEqual(state['title'], 'Public')
                    self.assertTrue(item(state, 'Menu')['expanded'])
                    self.assertEqual(item(state, 'Item')['href'], '/item')
                    state = reply(p, 'click ' + ref(state, 'Blocked'))
                    self.assertIn('cross-origin', state['status'])
                    self.assertEqual(state['url'], ORIGIN + '/start')
                    state = reply(p, 'fill ' + ref(state, 'Term') + ' Red Kite')
                    reply(p, 'screenshot')
                    self.assertEqual(reply(p, 'observe'), state)
                    p.stdin.write(('click ' + ref(state, 'Find') + '\n').encode())
                    p.stdin.flush()
                    self.serve(context, pairs[1][1], '/find?q=Red+Kite', response('<p>Found</p>'))
                    result = reply(p)
                    self.assertEqual(result['url'], ORIGIN + '/find?q=Red+Kite')
                    self.assertEqual(result['text'], 'Found')
                    self.assertEqual(reply(p, 'screenshot'), reply(p, 'screenshot'))
                    self.assertEqual(reply(p, 'observe'), result)
                    p.communicate(b'quit\n', timeout=5)
                    self.assertEqual(p.returncode, 0)
                finally:
                    if p.poll() is None:
                        p.kill()

    def test_redirect_assets_and_disabled_scripts(self):
        page = '''<title>Reader</title><link rel="stylesheet" href="theme.css">
            <p id="label">Welcome</p><img src="../logo.png" alt="missing">
            <button onclick="document.title='Clicked'">Run</button>
            <script>document.title='Executed'</script><script src="external.js"></script>'''
        logo = BytesIO()
        Image.new('RGB', (19, 13), '#ed6023').save(logo, 'PNG')
        frame = self.work / 'frame.png'
        doc = self.browse([
            ('/entry', redirect('/docs/page.html')),
            ('/docs/page.html', response(page)),
            ('/docs/theme.css', response('#label { color:#18589a }', 'text/css')),
            ('/logo.png', response(logo.getvalue(), 'image/png')),
        ], 'tab', 'enter', png=frame)
        self.assertEqual(doc['url'], ORIGIN + '/docs/page.html')
        self.assertEqual(doc['title'], 'Reader')
        self.assertEqual(doc['message'], '')
        self.assertEqual(doc['nodes'][doc['focus']]['tag'], 'button')
        self.assertEqual(next(n for n in doc['nodes'] if n['id'] == 'label')['ink'], 0x18589a)
        x, y, w, h = next(n for n in doc['nodes'] if n['tag'] == 'img')['box']
        self.assertEqual((w, h), (19, 13))
        with Image.open(frame) as image:
            self.assertEqual(image.convert('RGB').getpixel((x + w // 2, y + h // 2)), (237, 96, 35))

    def test_static_webp_and_image_fallback(self):
        def webp(size, **options):
            out = BytesIO()
            Image.new('RGB', size, '#1973ca').save(out, 'WEBP', lossless=True, **options)
            return out.getvalue()

        size = (17, 11)
        still = webp(size)
        animated = webp(size, save_all=True, append_images=[Image.new('RGB', size)])
        assets = [('/still', response(still, 'Image/WebP; version=1')),
                  ('/mistyped.webp', response(still, 'image/webp-extra')),
                  ('/broken', response(still[:25], 'image/webp')),
                  ('/bare', response(still[12:], 'image/webp')),
                  ('/wide', response(webp((4097, 1)), 'image/webp')),
                  ('/animated', response(animated, 'image/webp'))]
        page = ''.join(f'<img src="{path}" alt="{path}">' for path, _ in assets)
        frame = self.work / 'webp.png'
        doc = self.browse([('/', response(page)), *assets], png=frame)
        self.assertEqual([d['text'] for d in doc['draws'] if d['text']],
                         [path for path, _ in assets[1:]])
        x, y, w, h = next(n['box'] for n in doc['nodes'] if n['tag'] == 'img')
        self.assertEqual((w, h), size)
        with Image.open(frame) as image:
            self.assertEqual(image.convert('RGB').getpixel((x + w // 2, y + h // 2)), (25, 115, 202))

    def test_cross_origin_assets_and_asset_redirect(self):
        page = '''<link rel="stylesheet" href="https://other.test/style.css">
            <img src="https://other.test/direct.png" alt="direct">
            <img src="via.png" alt="redirected">'''
        doc = self.browse([
            ('/', response(page)),
            ('/via.png', redirect('https://other.test/logo.png')),
        ])
        self.assertEqual([d['text'] for d in doc['draws'] if d['text']], ['direct', 'redirected'])
        self.assertIn('Some styles unavailable', doc['status'])

    def test_missing_sheet_does_not_mask_field_or_find_status(self):
        page = '''<link rel=stylesheet href="https://other.test/missing.css">
            <p>Story</p><input type=search>'''
        entry = [('/', response(page))]
        self.assertEqual(self.browse(entry, 'find:story')['status'], '1 of 1')
        # An empty status allows the chrome to show the search URL warning.
        self.assertEqual(self.browse(entry, 'tab')['status'], '')

    def test_external_icons_are_image_only(self):
        icon = '<svg viewBox="0 0 8 8"><path d="M0 0H8V8H0Z"/></svg>'
        html = '<img alt="not an icon" src="icon.svg">'
        for mime, body, allowed in [('Image/Svg+Xml; charset=utf-8', icon, True),
                                    ('image/svg+xmlbad', icon, False), ('text/xml', icon, False),
                                    ('image/svg+xml', icon + '<script/>', False)]:
            doc = self.browse([('/', response(html)), ('/icon.svg', response(body, mime))])
            self.assertEqual(any(r['kind'] == 3 for r in doc['draws']), allowed, mime)
            self.assertEqual([r['text'] for r in doc['draws'] if r['text']],
                             [] if allowed else ['not an icon'])
        self.browse([('/icon.svg', response(icon, 'image/svg+xml'))], error='Unsupported')

    def test_only_potential_screen_sheets_are_requested(self):
        html = '''<link rel=stylesheet href="dark.css" media="(prefers-color-scheme:dark)">
            <link rel=stylesheet href="print.css" media=print>
            <link rel=stylesheet href="disabled.css" disabled>
            <link rel=stylesheet href="small.css" media="(max-width:480px)">
            <p id=text>Chapter</p>'''
        doc = self.browse([('/', response(html)),
                           ('/small.css', response('p{color:#123456}', 'text/css'))],
                          'resize:320x400')
        self.assertEqual(next(n['ink'] for n in doc['nodes'] if n['id'] == 'text'), 0x123456)

    def test_over_budget_web_styles_fall_back_as_a_whole(self):
        # A large responsive sheet can hit the rule limit on load or after
        # resize. No partial colors, repeated fetches or web scripts survive.
        html = '''<title>Article</title><link rel=stylesheet href="app.css">
            <script>document.title='Changed'</script><body><p hidden>Hidden</p>
            <p id=copy>Reader</p><b style="display:none">Omitted</b>
            <a href="/next" style="color:#123456">Continue</a>'''
        first = 'p{color:white;background:#222}'
        more = 'main{font-size:20px}' * 512
        for css, actions in [(first + more, ()),
                             (first + '@media(max-width:400px){' + more + '}',
                              ('resize:320x480', 'resize:640x480'))]:
            exchanges = [('/', response(html)), ('/app.css', response(css, 'text/css'))]
            doc = self.browse(exchanges, *actions)
            self.assertEqual(doc['title'], 'Article')
            self.assertIn('Using basic layout', doc['status'])
            self.assertEqual([d['text'] for d in doc['draws'] if d['text']], ['Reader', 'Continue'])
            p = next(n for n in doc['nodes'] if n['id'] == 'copy')
            self.assertEqual((p['ink'], p['fill']), (0x202124, 0x1000000))
            self.assertEqual(next(n['ink'] for n in doc['nodes'] if n['tag'] == 'a'), 0x123456)
            wide = self.browse(exchanges, *actions, 'resize:1280x680')
            x, _, width, height = next(n['box'] for n in wide['nodes'] if n['id'] == 'copy')
            self.assertEqual((x, width, height), (256, 768, 24))
            next_page = self.browse(exchanges + [('/next', response('Next'))], *actions,
                                    'tab', 'enter')
            self.assertEqual((next_page['url'], next_page['status']), (ORIGIN + '/next', ''))

    def test_navigation_disclosure_click_keyboard_and_resize(self):
        page = '''<title>Reader</title><style>button[aria-expanded=true] { color:#18589a }</style>
            <form action="/never"><nav><ul><li>
            <button type=button id=toggle aria-expanded=false aria-controls=links
                    onclick="document.title='Script'"><span>Products</span></button>
            <div id=links><a href="/item" id=item>Notebook</a></div>
            </li></ul></nav></form><a href="/after" id=after>After</a>'''
        entry = [('/menus', response(page))]
        closed = self.browse(entry, 'tab', 'tab')
        self.assertEqual(closed['nodes'][closed['focus']]['id'], 'after')
        self.assertNotIn('Notebook', [d['text'] for d in closed['draws']])
        x, y, w, h = next(n['box'] for n in closed['nodes'] if n['id'] == 'toggle')
        click = f'click:{x + w // 2},{y + h // 2}'
        for opening, closing in [(('tab', 'enter'), click), ((click,), 'enter')]:
            with self.subTest(opening=opening):
                doc = self.browse(entry, *opening, 'resize:400x520', 'tab')
                self.assertEqual(doc['title'], 'Reader')
                self.assertEqual(doc['url'], ORIGIN + '/menus')
                self.assertEqual(doc['nodes'][doc['focus']]['id'], 'item')
                self.assertIn('Notebook', [d['text'] for d in doc['draws']])
                self.assertEqual(next(n['ink'] for n in doc['nodes'] if n['id'] == 'toggle'), 0x18589a)
                doc = self.browse(entry, *opening, closing, 'resize:400x520')
                self.assertEqual(doc['nodes'][doc['focus']]['id'], 'toggle')
                self.assertNotIn('Notebook', [d['text'] for d in doc['draws']])

    def test_navigation_disclosure_initially_expanded(self):
        page = '''<div role=navigation><button type=button aria-expanded=true
            aria-controls=tools>Tools</button><ul id=tools><li>Editor</li></ul>
            <button type=button aria-expanded=false aria-controls=help>Help</button>
            <section id=help>Guide</section></div>'''
        entry = [('/', response(page))]
        for events, expected in [((), ['Editor']), (('tab', 'enter'), []),
                                 (('tab', 'tab', 'enter'), ['Editor', 'Guide'])]:
            with self.subTest(events=events):
                doc = self.browse(entry, *events)
                self.assertEqual([d['text'] for d in doc['draws'] if d['text'] in ('Editor', 'Guide')],
                                 expected)

    def test_navigation_disclosure_requires_unambiguous_adjacent_pair(self):
        page = '''<button type=button aria-expanded=false aria-controls=outside>X</button>
            <div id=outside>Outside</div><nav>
            <button aria-expanded=false aria-controls=implicit>X</button><div id=implicit>Implicit</div>
            <button type=submit aria-expanded=false aria-controls=send>X</button><div id=send>Send</div>
            <button type=button aria-expanded=mixed aria-controls=bad>X</button><div id=bad>Bad</div>
            <button type=button aria-controls=absent>X</button><div id=absent>Absent</div>
            <button type=button aria-expanded=false>X</button><div id=missing>Missing</div>
            <button type=button aria-expanded=false aria-controls="">X</button><div id="">Empty</div>
            <button type=button aria-expanded=false aria-controls="a b">X</button><div id="a b">List</div>
            <button type=button aria-expanded=false aria-controls=case>X</button><div id=Case>Case</div>
            <button type=button aria-expanded=false aria-controls=dup>X</button><div id=dup>Duplicate</div>
            <button type=button aria-expanded=false aria-controls=far>X</button><i></i><div id=far>Far</div>
            <button type=button aria-expanded=false aria-controls=gap>X</button>word<div id=gap>Gap</div>
            <button type=button aria-expanded=false aria-controls=text>X</button><p id=text>Paragraph</p>
            </nav><div hidden id=dup></div>'''
        doc = self.browse([('/', response(page))])
        drawn = {d['text'] for d in doc['draws']}
        self.assertFalse({'Outside', 'Implicit', 'Send', 'Bad', 'Absent', 'Missing', 'Empty', 'List', 'Case',
                          'Duplicate', 'Far', 'Gap', 'Paragraph'} - drawn)

    def test_navigation_disclosure_never_forces_visibility(self):
        page = '''<style>#css, #off { display:none }
            @media (max-width:500px) { #responsive { display:none } }</style><nav>
            <button type=button disabled aria-expanded=false aria-controls=a>X</button><div id=a>A</div>
            <button type=button hidden aria-expanded=false aria-controls=b>X</button><div id=b>B</div>
            <button type=button id=off aria-expanded=false aria-controls=c>X</button><div id=c>C</div>
            <button type=button aria-expanded=false aria-controls=hid>X</button><div id=hid hidden>H</div>
            <button type=button aria-expanded=false aria-controls=css>X</button><div id=css>D</div>
            <button type=button id=responsive aria-expanded=false aria-controls=live>X</button>
            <div id=live>Live</div>
            <button type=button aria-disabled=true aria-expanded=false aria-controls=e>X</button><div id=e>E</div>
            <button type=button aria-hidden=true aria-expanded=false aria-controls=f>X</button><div id=f>F</div>
            </nav>'''
        entry = [('/', response(page))]
        events = ('tab', 'enter', 'tab', 'enter', 'tab', 'resize:400x480')
        narrow = self.browse(entry, *events)
        self.assertEqual(narrow['nodes'][narrow['focus']]['id'], 'responsive')
        self.assertIn('Live', [d['text'] for d in narrow['draws']])
        doc = self.browse(entry, *events, 'enter', 'resize:640x480')
        self.assertEqual([d['text'] for d in doc['draws'] if d['text'] and d['text'] != 'X'],
                         ['A', 'B', 'C', 'E', 'F'])

    def test_navigation_disclosure_limit_leaves_excess_panels_readable(self):
        panels = ('div', 'ul', 'ol', 'menu', 'section')
        page = '<nav>' + ''.join(
            f'<button type=button aria-expanded=false aria-controls=p{i}>X</button>'
            f'<{tag} id=p{i}>Item{i}</{tag}>' for i, tag in enumerate(panels * 13)) + '</nav>'
        doc = self.browse([('/', response(page))])
        self.assertEqual([n['id'] for n in doc['nodes'] if n['id'] and n['display']], ['p64'])

    def test_get_query_on_wire_and_fragment_only_in_browser(self):
        page = '''<form method="get" action="../find?stale#match">
            <input name="q"><button name="go" value="ok">Search</button></form>'''
        target = '/find?q=snow+%26+caf%C3%A9%2B&go=ok'
        doc = self.browse([
            ('/docs/search', response(page)),
            (target, response('<title>Results</title>')),
        ], 'tab', 'replace:snow & café+', 'tab', 'enter')
        self.assertEqual(doc['url'], ORIGIN + target + '#match')
        self.assertEqual(doc['title'], 'Results')

    def test_cross_origin_get_stays_on_page(self):
        page = '<form action="https://other.test/find"><input name=q value=snow></form>'
        doc = self.browse([('/search', response(page))], 'tab', 'enter')
        self.assertEqual(doc['url'], ORIGIN + '/search')
        self.assertIn('Blocked form', doc['status'])

    def test_query_redirect_stays_bound_after_query_removed(self):
        page = '<form action="/find"><input name=q value=snow></form>'
        away = redirect('https://other.test/results')
        for hops in [[('/find?q=snow', away)], [('/find?q=snow', redirect('/next')), ('/next', away)]]:
            with self.subTest(hops=len(hops)):
                self.browse([('/search', response(page)), *hops], 'tab', 'enter',
                            error='Cross-origin redirect blocked')

    def test_certificate_trust_and_hostname(self):
        with self.subTest(reason='untrusted issuer'):
            self.browse([('/', None)], ca='other.test', error='certificate')
        with self.subTest(reason='trusted but wrong hostname'):
            self.browse([('/', None)], cert='other.test', ca='other.test', error='certificate')


if __name__ == '__main__':
    unittest.main()
