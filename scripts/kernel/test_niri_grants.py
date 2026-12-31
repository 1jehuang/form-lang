"""One real disposable Niri window. No host playback, DNS or network access."""
from contextlib import nullcontext, redirect_stderr
import io
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import ANY, patch

from PIL import ImageGrab

import niri_desktop as live
from test_niri_desktop import display

URL = 'https://example.com/'
# Three stereo frames, also four RGB triples. Include NUL, LF, ESC and non-UTF8.
BODY = bytes((17, 101, 229, 0, 255, 83, 201, 35, 10, 78, 27, 134))


class Grants(unittest.TestCase):
    def test_exclusive(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            store = Path(tmp).resolve()
            argv = ['desktop', '--audio', '--https', URL, '--volume', str(live.volume_dir(store))]
            with patch.object(sys, 'argv', argv), patch.object(live, 'stage', side_effect=AssertionError) as stage, \
                    redirect_stderr(io.StringIO()) as err, self.assertRaises(SystemExit) as exc:
                live.main()
            self.assertEqual(exc.exception.code, 2)
            self.assertIn('not allowed with argument --https', err.getvalue())
            stage.assert_not_called()
            with self.assertRaisesRegex(ValueError, 'disposable desktop'):
                live.stage(store, persistent=True, audio=True, web=True)
            self.assertEqual(list(store.iterdir()), [])

    def viewer(self):
        # Run GTK in a fresh interpreter with only the private display's environment.
        work = Path(os.environ['TMPDIR'])

        def fetch(url, *, cancel):
            (work / 'requested').touch()
            return 200, BODY, True

        class Capture(io.BytesIO):
            def write(self, data):
                n = super().write(data)
                (work / 'played').touch()
                return n

        pcm = Capture()
        with patch.object(live.niri_audio, 'playback', return_value=nullcontext(pcm)) as playback, \
                patch.object(live.niri_web.https_guest, 'fetch', side_effect=fetch) as request:
            self.assertEqual(live.main(), 0)
            playback.assert_called_once_with(True)
            request.assert_called_once_with(URL, cancel=ANY)
            self.assertEqual(pcm.getvalue(), BODY)

    def test_joined(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                display(Path(tmp).resolve()) as env:
            env.update(LIBGL_ALWAYS_SOFTWARE='1', LP_NUM_THREADS='1', JCODE_SCRATCH_DIR=env['TMPDIR'])
            cmd = [sys.executable, '-B', '-c', 'from test_niri_grants import Grants; Grants().viewer()',
                   '--audio', '--https', URL]
            with subprocess.Popen(cmd, cwd=Path(__file__).resolve().parent, env=env,
                                  stderr=subprocess.PIPE, start_new_session=True) as window:
                try:
                    self.exercise(window, env, Path(tmp))
                finally:
                    if window.poll() is None:
                        os.killpg(window.pid, signal.SIGKILL)

    def exercise(self, window, env, work):
        def xdo(*args):
            return subprocess.check_output(['xdotool', *args], env=env, timeout=10)

        def enter(command):
            xdo('type', '--delay', '0', command)
            xdo('key', '--delay', '0', 'Return')

        def wait(label, condition):
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                if window.poll() is not None:
                    self.fail((label, window.returncode, window.stderr.read()[-2000:]))
                if condition():
                    return
                time.sleep(.08)
            self.fail(label)

        def screen():
            return ImageGrab.grab(xdisplay=env['DISPLAY'])

        def visible(rgb):
            # Require whole horizontal runs in file order, not isolated text pixels.
            pixels = screen().crop((0, 20, 148, live.HEIGHT)).tobytes()
            for i in range(0, len(rgb), 3):
                left, run, pixels = pixels.partition(rgb[i:i+3] * 64)
                if not run or len(left) % 3:
                    return False
            return True

        wait('Foot', lambda: screen().getpixel((live.WIDTH // 2, 300)) == (137, 220, 235))
        wid = xdo('search', '--onlyvisible', '--name', '^Form KVM').strip().decode()
        xdo('windowfocus', '--sync', wid)
        # Arm a raw read before the shortcut. Only the subsequent ordinary x may
        # reach it. Render the file itself, not colors supplied in the command.
        enter(r"[[ ! -e /tmp/web.html && ! -e /usr/bin/save ]] && printf '\e[48;2;145;42;177m            \e[m\n' "
              r"&& read -rsn1 key && [[ $key == x ]] && play /tmp/web.html && tclsh <<< "
              r"""'binary scan [read [open /tmp/web.html rb]] cu* rgb; """
              r"""foreach {r g b} $rgb {puts "\033\[48;2;$r;$g;${b}m            \033\[m"}'""")
        wait('ready for shortcut', lambda: visible(bytes((145, 42, 177))))
        self.assertFalse((work / 'requested').exists())
        xdo('key', '--delay', '0', 'ctrl+alt+h')
        wait('import queued', lambda: b'Queued /tmp/web.html' in xdo('getwindowname', wid))
        self.assertFalse((work / 'played').exists())
        xdo('key', '--delay', '0', 'x')
        wait('guest playback and RGB readback', lambda: (work / 'played').exists() and visible(BODY))
        enter('exit 0')
        self.assertEqual(window.wait(timeout=20), 0, window.stderr.read()[-2000:])


if __name__ == '__main__':
    unittest.main()
