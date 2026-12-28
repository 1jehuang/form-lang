"""Offline Qt HTML navigation, Lynx forms, HTTP errors and JavaScriptCore."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import browser_guest
from test_distro_boot import archive
from test_openbox_image import native as isolated_linux

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
PYTHON = '/usr/bin/python3'
LYNX = '/usr/bin/lynx'
ENV = dict(PATH='/usr/bin:/bin', LC_ALL='C', HOME='.', TMPDIR='.', TERM='dumb')
JOB = r'''
import os, socket, subprocess, sys
if sys.argv[1] == 'guest':
    os.chdir('/tmp')
open('site.cfg', 'w').write('ACCEPT_ALL_COOKIES:FALSE\n')
open('site.lss', 'w').close()
site = {
    '/': '<h1>Reading room</h1><a href="books/index">Catalogue</a>',
    '/books/index': '<p>Rock &amp; Roll &lt;live&gt;</p><form action="../search"><input name="q" value="blue" size="8"><input type="submit" value="Find"></form><a href="../gone">Archive</a>',
}
with socket.socket() as server:
    server.bind(('127.0.0.1', 0))
    server.listen(1)
    server.settimeout(5)
    port = server.getsockname()[1]
    assert port > 1023
    base = 'http://127.0.0.1:' + str(port)
    url = base + '/'
    for path in ['/', '/books/index', '/gone']:
        assert url == base + path, url
        cmd = ['/usr/bin/lynx', '-cfg=./site.cfg', '-lss=./site.lss', '-dump', '-width=72', url]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as browser:
            try:
                with server.accept()[0] as peer:
                    peer.settimeout(3)
                    request = b''
                    while b'\r\n\r\n' not in request:
                        block = peer.recv(4096)
                        assert block and len(request) < 16384
                        request += block
                    assert request.decode('ascii').split()[:2] == ['GET', path], request
                    status = '200 OK' if path in site else '404 Not Found'
                    body = site.get(path, '<h2>Archive unavailable</h2>')
                    peer.sendall(('HTTP/1.0 ' + status + '\r\nContent-Type: text/html\r\nContent-Length: ' + str(len(body)) + '\r\n\r\n' + body).encode())
                out, err = browser.communicate(timeout=5)
            except Exception:
                browser.kill()
                print(browser.communicate())
                raise
            text = ' '.join(out.decode('ascii').split())
            print(browser.returncode, text.replace(base, 'SITE'))
            if path != '/gone':
                url = text.split()[-1]
'''
EXPECTED = '''0 Reading room [1]Catalogue References 1. SITE/books/index
0 Rock & Roll <live> blue____ Find [1]Archive References 1. SITE/gone
1 Archive unavailable
'''


class BrowserJobs(unittest.TestCase):
    screenshots = None

    def test_graphical_browser(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            root.mkdir()
            browser_guest.stage(root)
            image = base / 'browser.cpio'
            archive(root, image)
            ref = isolated_linux(root)
            result = browser_guest.guest(image)
            for run in (ref, result):
                self.assertEqual((run.returncode, run.stderr), (0, b''), run.stdout[:200])
            self.assertEqual(result.stdout, ref.stdout)
            length, payload = result.stdout.split(b'\n', 1)
            frames = payload[:int(length)], payload[int(length):]
            self.assertNotEqual(*frames)
            for frame in frames:
                self.assertTrue(frame.startswith(b'\x89PNG\r\n\x1a\n\0\0\0\rIHDR'))
                self.assertEqual(frame[16:24], (600).to_bytes(4, 'big') + (580).to_bytes(4, 'big'))
                self.assertTrue(frame.endswith(b'IEND\xaeB`\x82'))

            # The wrong URL still serves identical article content. The stale
            # color changes only CSS, not the URL, document title or text.
            for run, source in ((isolated_linux, root), (browser_guest.guest, image)):
                for mode, status in (('wrong-link', 41), ('stale-color', 43)):
                    reject = run(source, mode)
                    self.assertEqual((reject.returncode, reject.stdout, reject.stderr),
                                     (status, b'', b''), (run.__name__, mode))
            if self.screenshots is not None:
                self.screenshots.mkdir(mode=0o700)
                for name, data in zip(('desktop.png', 'tools.png'), frames):
                    with (self.screenshots / name).open('xb') as out:
                        out.write(data)

    def run_job(self, args, env):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
            result = subprocess.run(args, cwd=work, env=env, stdin=subprocess.DEVNULL,
                                    capture_output=True, text=True, timeout=45)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def native(self, job=JOB):
        return self.run_job([PYTHON, '-IBSu', '-c', job, 'native'], ENV)

    def test_native(self):
        self.assertEqual(self.native(), EXPECTED)

    def test_bad_response(self):
        wrong = self.native(JOB.replace('blue', 'pink'))
        self.assertIn('pink____', wrong)
        with self.assertRaises(AssertionError):
            self.assertEqual(wrong, EXPECTED)

    def test_webkit_engine(self):
        # Run the stock engine without JIT. The guest's W^X policy does not
        # have to change to support JS, and this is not a test of a GUI port.
        jsc = '/usr/lib/webkitgtk-6.0/jsc'
        program = '''const v = Uint8Array.from({length:256}, (_,i) => i);
            Promise.resolve(v.slice(0, LIMIT).reduce((a,b) => a+b))
                .then(sum => print(JSON.stringify({sum, swatches:v.length})));'''
        env = dict(PATH='/usr/bin', LANG='C', LC_ALL='C')
        for end in (128, 256):
            with self.subTest(end=end):
                cmd = [jsc, '--useJIT=false', '-e', program.replace('LIMIT', str(end))]
                expected = '{"sum":%d,"swatches":256}\n' % sum(range(end))
                self.assertEqual(self.run_job(cmd, env), expected)
                output = self.run_job([KERNEL, '--kvm', '--report', '--memory', '768',
                                       '--', *cmd], env)
                self.assertEqual(output, 'Form Kernel: x86_64\n' + expected +
                                 '\nForm Kernel: exit 0x0 \n')

    def test_guest(self):
        native = self.native()
        self.assertEqual(native, EXPECTED)
        args = [KERNEL, '--kvm', '--report', '--memory', '512']
        lib = Path(subprocess.check_output(
            [PYTHON, '-IBS', '-c', 'import sysconfig; print(sysconfig.get_path("stdlib"))'],
            env=ENV, text=True, timeout=5).strip())
        self.assertEqual(lib.parent, Path('/usr/lib'))
        for tool in (PYTHON, LYNX):
            args.extend(['--elf', tool, tool])
        for package in ('.', 'encodings', 're', 'collections'):
            for src in sorted((lib / package).glob('*.py')):
                args.extend(['--file', src, src])
        modules = {'_socket', '_posixsubprocess', 'fcntl', 'math', 'select', '_struct'}
        for ext in sorted((lib / 'lib-dynload').glob('*.so')):
            if ext.name.split('.')[0] in modules:
                args.extend(['--elf', ext, ext])
        for key, value in ENV.items():
            args.extend(['--env', f'{key}={value}'])
        args.extend(['--', PYTHON, '-IBSu', '-c', JOB, 'guest'])
        output = self.run_job(args, {'PATH': ENV['PATH']})
        self.assertEqual(output, 'Form Kernel: x86_64\n' + native + '\nForm Kernel: exit 0x0 \n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument('--screenshots', type=Path)
    options, args = parser.parse_known_args()
    BrowserJobs.screenshots = options.screenshots
    unittest.main(argv=[sys.argv[0], *args])
