"""Exercise the GTK window on its own private host Xvfb, never the user's display."""
import argparse
from contextlib import contextmanager
import os
from pathlib import Path
import secrets
import select
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch
import zlib

from PIL import ImageGrab

import niri_desktop as live


@contextmanager
def display(work):
    # A second Xvfb outside the VM gives the viewer and test driver an isolated
    # display of their own. It never shares the guest cookie or an inherited one.
    auth = work / 'auth'
    auth.write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
    auth.chmod(0o600)
    env = dict(live.boot.ENV, XAUTHORITY=str(auth), HOME=str(work), TMPDIR=str(work),
               XDG_RUNTIME_DIR=str(work), GDK_BACKEND='x11', NO_AT_BRIDGE='1')
    with subprocess.Popen(['Xvfb', '-displayfd', '1', '-auth', auth, '-nolisten', 'tcp',
                           '-screen', '0', '1280x800x24', '-noreset'],
                          env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as server:
        try:
            if not select.select([server.stdout], [], [], 15)[0]:
                raise TimeoutError('waiting for private Xvfb')
            number = server.stdout.readline().strip()
            if not number.isdigit():
                raise RuntimeError('private Xvfb failed', server.stderr.read()[-1000:])
            env['DISPLAY'] = ':' + number.decode()
            with patch.dict(os.environ, XAUTHORITY=str(auth)):
                yield env
        finally:
            server.terminate()


class LiveDesktop(unittest.TestCase):
    def test_volume_path(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            base = Path(tmp).resolve()
            dedicated = base / 'dedicated'
            dedicated.mkdir(mode=0o700)
            self.assertEqual(live.volume_dir(dedicated), dedicated)
            link = base / 'link'
            link.symlink_to(dedicated)
            private_home = base / 'home'
            private_home.mkdir(mode=0o700)
            shared = base / 'shared'
            shared.mkdir()
            shared.chmod(0o755)
            with patch.dict(os.environ, HOME=str(private_home)):
                for path in (link, shared, private_home, base, Path('.'), base / 'absent'):
                    with self.assertRaises(argparse.ArgumentTypeError):
                        live.volume_dir(path)

    def test_window(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                display(Path(tmp).resolve()) as env:
            volume = Path(tmp).resolve() / 'volume'
            volume.mkdir(mode=0o700)
            saved = None
            for _ in range(2):
                with subprocess.Popen([sys.executable, '-B', live.__file__, '--volume', volume],
                                      env=env, stderr=subprocess.PIPE, start_new_session=True) as window:
                    try:
                        saved = self.exercise(window, env, saved)
                    finally:
                        if window.poll() is None:
                            os.killpg(window.pid, signal.SIGKILL)
                self.assertEqual([p.name for p in volume.iterdir()], ['form.volume'])

    def exercise(self, window, env, saved):
        def xdo(*args):
            return subprocess.check_output(['xdotool', *args], env=env, timeout=10)

        def wait_for(label, condition):
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                if window.poll() is not None:
                    self.fail((label, window.returncode, window.stderr.read()[-2000:]))
                screen = ImageGrab.grab(xdisplay=env['DISPLAY'])
                if condition(screen):
                    return
                time.sleep(.08)
            self.fail('no visible response: ' + label)

        def enter(command):
            xdo('type', '--delay', '6', command)
            xdo('key', 'Return')

        def color():
            return (80 + secrets.randbelow(128), 32 + secrets.randbelow(64), 160 + secrets.randbelow(80))

        def marker(rgb):
            return r"printf '\e[48;2;%sm            \e[m\n'" % ';'.join(map(str, rgb))

        def visible(rgb):
            return lambda screen: screen.crop((16, 50, 148, 750)).tobytes().count(bytes(rgb)) > 1000

        def header(rgb):
            return lambda s: s.crop((380, 75, 1100, 135)).getcolors() == [(720 * 60, rgb)]

        read_color = r'''printf '\e[48;2;%sm            \e[m\n' "$(<answer)"'''
        wait_for('Waybar and Foot', lambda s: s.getpixel((1000, 15)) == (18, 52, 86) and
                 s.getpixel((1000, 600)) == (36, 36, 36))
        wid = xdo('search', '--onlyvisible', '--name', '^Form KVM').strip().decode()
        xdo('windowfocus', '--sync', wid)
        if saved:
            # A fresh boot and image. The command contains no copy of the saved value.
            enter(read_color)
            wait_for('cold reopen', visible(saved))
            enter('exit 23')
            self.assertEqual(window.wait(timeout=15), 23, window.stderr.read()[-2000:])
            return
        # These true-color blocks can only result from executing the command,
        # not the shell echo, cursor blink, clock, or a prerecorded screenshot.
        ready, clicked = color(), color()
        enter(r"printf '\e[?1000h\e[?1006h'; " + marker(ready) +
              r"; read -rs -d m p; printf '\e[?1000l\e[?1006l'; [[ $p == $'\e[<0;'*M* ]] && " + marker(clicked))
        wait_for('typed challenge', visible(ready))
        xdo('mousemove', '--window', wid, '320', '360', 'click', '1')
        wait_for('Foot SGR mouse press and release', visible(clicked))
        enter('nano -I answer')
        wait_for('nano', lambda s: s.crop((20, 720, 1200, 780)).tobytes().count(b'\xff\xff\xff') > 2000)
        saved = color()
        xdo('type', '--delay', '10', ';'.join(map(str, saved)))
        xdo('key', '--delay', '120', 'ctrl+o', 'Return', 'ctrl+x')
        wait_for('shell after nano', visible(clicked))
        enter(read_color)
        wait_for('saved file contents', visible(saved))
        xdo('key', 'alt+b')
        wait_for('help viewer', header((24, 55, 86)))
        xdo('key', '--delay', '100', 'Tab', 'Return')
        wait_for('help link', header((0, 100, 94)))
        xdo('key', 'ctrl+bracketleft')
        wait_for('help back', header((24, 55, 86)))
        xdo('key', 'alt+q')
        wait_for('back to shell', visible(saved))
        xdo('key', 'alt+2')
        wait_for('workspace two', lambda s: not visible(saved)(s))
        xdo('key', 'alt+Return')
        wait_for('second terminal', lambda s: s.getpixel((1000, 600)) == (36, 36, 36))
        checked = color()
        enter('form --check /double.form && ' + marker(checked))
        wait_for('Form checker', visible(checked))
        xdo('key', 'alt+1')
        wait_for('original shell', visible(saved))
        enter('exit 0')
        self.assertEqual(window.wait(timeout=15), 0, window.stderr.read()[-2000:])
        return saved

    def test_input(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            image = live.stage(Path(tmp).resolve())
            self.assertLess(image.stat().st_size, 1 << 30)
            for data, expected in [(b'', 0), (live.EVENT.pack(3, 0, live.WIDTH, 4), 65), (b'\x01', 65)]:
                with self.subTest(data=data), live.launch(image) as desktop:
                    desktop.writer.write(data)
                    desktop.writer.close()
                    deadline = time.monotonic() + 60
                    while (result := desktop.pump()) is None:
                        if time.monotonic() > deadline:
                            self.fail('guest shutdown timeout')
                        time.sleep(.005)
                    self.assertEqual(result, expected, desktop.log)
                    self.assertGreater(desktop.screen.frames, 0)
                    self.assertIn(b'quitting as requested', desktop.log)

    def test_decoder(self):
        def strip(y, rows, payload):
            return live.STRIP.pack(y, rows, len(payload)) + payload

        screen = live.Screen()
        with self.assertRaises(ValueError):
            screen.feed(strip(0, 1, zlib.compress(bytes(live.STRIDE))))
        initial = strip(0, live.HEIGHT, zlib.compress(bytes(live.HEIGHT * live.STRIDE)))
        change = strip(3, 1, zlib.compress(b'x' * live.STRIDE))
        screen = live.Screen()
        for chunk in [initial[:2], initial[2:-5], initial[-5:] + change]:
            screen.feed(chunk)
        self.assertEqual(screen.frames, 2)
        self.assertEqual(screen.pixels.count(b'x'), live.STRIDE)
        for bad in [strip(live.HEIGHT, 1, b'x'), strip(0, 0, b'x'), strip(0, 1, b'x' * 20000),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE + 1))),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE)) + b'x'),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE))[:-1])]:
            screen.pending.clear()
            with self.assertRaises(ValueError):
                screen.feed(bad)


if __name__ == '__main__':
    unittest.main()
