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
else:
    import build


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
                self.assertNotIn('Cookie', headers)
                self.assertNotIn('Authorization', headers)
                tls.sendall(reply)
        except (ssl.SSLError, ConnectionError):
            # TLS backends can report a fatal alert or simply close the socket.
            if reply is not None:
                raise

    def browse(self, exchanges, *events, png=None, error=None, cert='reader.test', ca='reader.test'):
        cmd = [self.browser, ORIGIN + exchanges[0][0], '--dump', '--size', '640x480']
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
        if error:
            self.assertEqual(proc.returncode, 1, err)
            self.assertIn(error, err)
            self.assertFalse(out)
            return
        self.assertEqual(proc.returncode, 0, err)
        return json.loads(out)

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

    def test_cross_origin_assets_and_asset_redirect(self):
        page = '''<link rel="stylesheet" href="https://other.test/style.css">
            <img src="https://other.test/direct.png" alt="direct">
            <img src="via.png" alt="redirected">'''
        doc = self.browse([
            ('/', response(page)),
            ('/via.png', redirect('https://other.test/logo.png')),
        ])
        self.assertEqual([d['text'] for d in doc['draws'] if d['text']], ['direct', 'redirected'])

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
