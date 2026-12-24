import os
from pathlib import Path
import subprocess as sp
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
FONT = Path('/usr/share/fonts/liberation/LiberationMono-Regular.ttf')
XML = Path('/usr/share/wayland-protocols/stable/xdg-shell/xdg-shell.xml')


class Foot(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR'))
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        build = dict(cwd=self.root, check=True, timeout=20,
                     env={'PATH': '/usr/bin', 'TMPDIR': str(self.root)})
        for mode, output in [('server-header', 'xdg.h'), ('private-code', 'xdg.c')]:
            sp.run(['wayland-scanner', mode, XML, output], **build)
        sp.run(['cc', '-Wall', '-Werror', '-I.', Path(__file__).resolve().with_name('foot_surface.c'),
                'xdg.c', '-lwayland-server', '-o', 'probe'], **build)
        (self.root / 'empty').write_bytes(b'\n')
        (self.root / 'fonts').mkdir()
        (self.root / 'fonts/font.ttf').write_bytes(FONT.read_bytes())

    def run_one(self, text, guest):
        home = '/tmp' if guest else str(self.root)
        env = dict(XCOMPOSEFILE=home+"/empty", TMPDIR=home,
                   FOOT_CONFIG=home+'/empty', HOME=home, XDG_RUNTIME_DIR=home,
                   FONTCONFIG_FILE=home+'/fonts.conf', LC_ALL='C.UTF-8',
                   PATH='/usr/bin:/bin', WAYLAND_DISPLAY='invalid')
        (self.root / 'fonts.conf').write_text(
            f'<fontconfig><dir>{home}/fonts</dir><cachedir>{home}/cache</cachedir></fontconfig>')
        args = ['./probe', text]
        if guest:
            args = [KERNEL, '--kvm', '--report', '--memory', '768', '--elf', '/probe',
                    self.root / 'probe', '--elf', '/usr/bin/foot', '/usr/bin/foot',
                    '--elf', '/bin/sh', '/bin/sh']
            locale = Path('/usr/lib/locale/C.utf8')
            for file in locale.rglob('*'):
                if file.is_file():
                    args.extend(['--file', file, file])
            for f in ['empty', 'fonts.conf', 'fonts/font.ttf']:
                args.extend(['--file', '/tmp/'+f, self.root / f])
            for k, v in env.items():
                args.extend(['--env', f'{k}={v}'])
            args.extend(['--', '/probe', text])
        result = sp.run(args, cwd=self.root, env=env, stdin=sp.DEVNULL,
                        capture_output=True, timeout=30 if guest else 10)
        log = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0, log)
        if guest:
            self.assertTrue(result.stdout.endswith(b'\nForm Kernel: exit 0x0 \n'), log)
        rows = [line.split() for line in result.stdout.splitlines()
                if line.startswith(text.encode() + b' ')]
        self.assertEqual(len(rows), 1, log)
        label, size, digest = rows[0]
        self.assertRegex(size, rb'^[1-9][0-9]*x[1-9][0-9]*$')
        self.assertRegex(digest, rb'^[0-9a-f]{8}$')
        return size, digest

    def frames(self, guest):
        frames = [self.run_one(letter * 16, guest) for letter in 'MW']
        self.assertEqual(frames[0][0], frames[1][0])
        self.assertNotEqual(frames[0][1], frames[1][1])
        return frames

    def test_native(self):
        self.frames(False)

    def test_kvm(self):
        self.assertEqual(self.frames(False), self.frames(True))


if __name__ == '__main__':
    unittest.main()
