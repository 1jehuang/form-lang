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
                           '-screen', '0', f'{live.WIDTH}x{live.HEIGHT}x24', '-noreset'],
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
            pending = dedicated / 'form.pending'
            pending.touch(mode=0o600)
            with self.assertRaises(argparse.ArgumentTypeError):
                live.volume_dir(dedicated)  # No previous commit to recover.
            committed = dedicated / 'form.volume'
            committed.touch(mode=0o600)
            self.assertEqual(live.volume_dir(dedicated), dedicated)
            pending.chmod(0o644)
            with self.assertRaises(argparse.ArgumentTypeError):
                live.volume_dir(dedicated)
            pending.unlink()
            for link_to in (pending.hardlink_to, pending.symlink_to):
                link_to(committed)
                with self.assertRaises(argparse.ArgumentTypeError):
                    live.volume_dir(dedicated)
                pending.unlink()
            (dedicated / 'other').touch(mode=0o600)
            with self.assertRaises(argparse.ArgumentTypeError):
                live.volume_dir(dedicated)

    def test_window(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                display(Path(tmp).resolve()) as env:
            volume = Path(tmp).resolve() / 'volume'
            volume.mkdir(mode=0o700)
            colors = checkpoint = None
            for boot in range(2):
                with subprocess.Popen([sys.executable, '-B', live.__file__, '--volume', volume],
                                      env=env, stderr=subprocess.PIPE, start_new_session=True) as window:
                    try:
                        if boot == 0:
                            colors = self.exercise(window, env, None)
                        else:
                            checkpoint = self.exercise(window, env, colors)
                    finally:
                        if window.poll() is None:
                            os.killpg(window.pid, signal.SIGKILL)
                expected = {'form.volume', 'form.pending'} if boot else {'form.volume'}
                self.assertEqual({p.name for p in volume.iterdir()}, expected)
            self.assertGreater((volume / 'form.pending').stat().st_size, 1 << 20)
            # The second session exited nonzero. Only the explicit checkpoint
            # should survive, not the subsequent edit. Supply neither answer.
            read = subprocess.run([live.boot.KERNEL, '--kvm', '--volume', live.volume_dir(volume), '--',
                                   '/usr/bin/bash', '--noprofile', '--norc', '-c',
                                   'read -r line </persist/progress && echo "$line"; exit 7'],
                                  env=live.boot.ENV, cwd=tmp, input=b'', capture_output=True, timeout=30)
            self.assertEqual((read.returncode, read.stdout), (7, checkpoint.encode() + b'\n'), read.stderr)
            self.assertFalse((volume / 'form.pending').exists())

    def exercise(self, window, env, saved):
        middle = live.WIDTH // 2
        cyan = (137, 220, 235)
        foreground = bytes.fromhex('cdd6f4')

        def xdo(*args):
            return subprocess.check_output(['xdotool', *args], env=env, timeout=10)

        # Under host load, delaying the release of a synthetic key can
        # trigger guest auto-repeat (including extra letters in commands).
        # Send each press/release together and pace only whole chords.
        def keys(*chords):
            for i, chord in enumerate(chords):
                if i:
                    time.sleep(.12)
                xdo('key', '--delay', '0', chord)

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
            xdo('type', '--delay', '0', command)
            keys('Return')

        used_colors = {saved}

        def color():
            while True:
                rgb = (80 + secrets.randbelow(128), 32 + secrets.randbelow(64), 160 + secrets.randbelow(80))
                if rgb not in used_colors:
                    used_colors.add(rgb)
                    return rgb

        def marker(rgb):
            return r"printf '\e[48;2;%sm            \e[m\n'" % ';'.join(map(str, rgb))

        def visible(rgb):
            return lambda screen: screen.crop((0, 20, 148, live.HEIGHT)).tobytes().count(bytes(rgb)) > 1000

        def check(label, command):
            rgb = color()
            enter(command + ' && ' + marker(rgb))
            wait_for(label, visible(rgb))
            return rgb

        def header(rgb):
            # Help opens in the right-hand column next to the first Foot.
            return lambda s: s.crop((middle + 400, 40, middle + 800, 110)).getcolors() == [(400 * 70, rgb)]

        def active_tab(x):
            return lambda s: s.getpixel((x, 19)) == cyan  # underline on the 20px panel

        def terminal(s):
            return (s.getpixel((middle, 300)) == cyan and s.getpixel((320, 360)) == (0, 0, 0)
                    and s.crop((0, 20, 800, 115)).tobytes().count(foreground) > 350)

        # Read the color from the added comment, not from the test driver.
        paint = r'''printf '\e[48;2;%sm            \e[m\n' "$rgb"'''
        wait_for('centered Waybar tab and half-width Foot', lambda s: active_tab(middle)(s) and terminal(s))
        wid = xdo('search', '--onlyvisible', '--name', '^Form KVM').strip().decode()
        xdo('windowfocus', '--sync', wid)
        if saved:
            # A fresh boot and image. No command contains the saved color.
            check('cold branch, history and clean tree',
                  r'''[[ $(git branch --show-current) == main && $(git log --format=%s) == $'edited\ninitial' ]]'''
                  ' && state=$(git status --porcelain) && [[ -z $state ]] && form --check double.form')
            check('interactive log and guest-local author and committer',
                  "git log --oneline && [[ $(git log -1 --format='%an:%ae:%cn:%ce') == "
                  "'Form Offline:offline@localhost:Form Offline:offline@localhost' ]]")
            enter('git cat-file blob HEAD:double.form >/tmp/committed && '
                  '[[ $(</tmp/committed) == "$(<double.form)" ]] && read -r tag rgb </tmp/committed && ' + paint)
            wait_for('cold reopen of the edited blob and working file', visible(saved))
            checkpoint = secrets.token_hex(12)
            check('explicit workspace checkpoint',
                  f'echo {checkpoint} >progress && save && echo later >progress')
            # Force a real monitor refusal after many complete rows. An
            # unconditional sync or a status-only stub must not look saved.
            check('oversize checkpoint rejected',
                  'for i in {0..64}; do head -c 1048576 /dev/zero >full$i || break; done; '
                  '[[ -s full64 ]] && ! save >/tmp/log 2>&1 && '
                  "grep -q 'Could not confirm' /tmp/log && ! grep -q 'Saved /persist' /tmp/log")
            enter('exit 23')
            self.assertEqual(window.wait(timeout=15), 23, window.stderr.read()[-2000:])
            return checkpoint
        # These true-color blocks can only result from executing the command,
        # not the shell echo, cursor blink, clock, or a prerecorded screenshot.
        # One wheel step can produce several reports. Drain them before typing.
        ready, clicked, scrolled = color(), color(), color()
        enter(r"printf '\e[?1000h\e[?1006h'; " + marker(ready) +
              r"; read -rs -d m p; [[ $p == $'\e[<0;'*M* ]] && " + marker(clicked) +
              r"; read -rs -d M w; printf '\e[?1000l\e[?1006l'; while read -rs -t .1 -d M; do :; done; "
              r"[[ $w == $'\e[<64;'* ]] && " + marker(scrolled))
        wait_for('typed challenge', visible(ready))
        xdo('mousemove', '--window', wid, '320', '360', 'click', '1')
        wait_for('Foot SGR mouse press and release', visible(clicked))
        xdo('click', '4')
        wait_for('Foot SGR scroll up', visible(scrolled))
        # Check the compositor's geometry AND the PTY, not just a CSS color.
        check('900px column under the 20px panel',
              '''[[ $(niri msg --json focused-window) == *'"window_size":[900,1105]'* ]]'''
              ' && size=$(stty size) && cols=${size#* } && (( cols > 0 ))')
        keys('alt+f')
        wait_for('maximized Foot', lambda s: s.getpixel((middle, 300)) == (0, 0, 0))
        check('1800px maximized column and resized PTY',
              '''[[ $(niri msg --json focused-window) == *'"window_size":[1800,1105]'* ]]'''
              ' && size=$(stty size) && (( ${size#* } == 2 * cols ))')
        keys('alt+f')
        wait_for('restored column', lambda s: s.getpixel((middle, 300)) == cyan)
        initial = check('initialize main and commit the demo',
                        'git init && [[ $(git branch --show-current) == main && -f .git/info/exclude ]] && '
                        'cp /double.form double.form && git add double.form && git commit -m initial')
        enter('nano -I double.form')
        shortcuts = (0, live.HEIGHT - 55, middle, live.HEIGHT)
        wait_for('nano', lambda s: s.crop(shortcuts).tobytes().count(foreground) > 2000)
        saved = color()
        xdo('type', '--delay', '0', '# ' + ';'.join(map(str, saved)))
        keys('Return', 'ctrl+o', 'Return', 'ctrl+x')
        wait_for('shell after nano', visible(initial))
        check('interactive status and diff', 'git status --short && git diff -- double.form')
        enter("[[ $(git status --porcelain) == ' M double.form' ]] && "
              "rgb=$(git diff -- double.form | sed -n 's/^+# //p') && " + paint)
        wait_for('unstaged edit and color from git diff', visible(saved))
        check('commit the checked edit', 'form --check double.form && git add double.form && git commit -m edited')
        keys('alt+b')
        home = header((24, 55, 86))
        wait_for('split help viewer', lambda s: home(s) and visible(saved)(s))
        # Two real Wayland toplevels. Select each from the center of Waybar
        # and require the next keyboard input to reach the selected client.
        wait_for('Help tab', active_tab(middle + 110))
        xdo('mousemove', '--window', wid, str(middle - 120), '10', 'click', '1')
        wait_for('Foot tab', active_tab(middle - 90))
        check('tab selected the session PTY', '''[[ $(niri msg --json focused-window) == *'"app_id":"foot"'* ]]''')
        xdo('mousemove', '--window', wid, str(middle + 60), '10', 'click', '1')
        wait_for('Help tab reselected', active_tab(middle + 110))
        keys('Tab', 'Return')
        wait_for('help link', header((0, 100, 94)))
        keys('ctrl+bracketleft')
        wait_for('help back', home)
        keys('alt+q')
        wait_for('back to shell', lambda s: visible(saved)(s) and not home(s))
        # The Form client (not the Qt reference) loads a local stylesheet,
        # its PNG and a link to the guide in a separate Wayland window.
        def page_color(screen, rgb):
            return screen.crop((middle, 115, live.WIDTH, live.HEIGHT)).tobytes().count(bytes(rgb))

        def start_page(screen):
            return page_color(screen, (23, 56, 102)) > 70000

        keys('alt+w')
        wait_for('Form browser', lambda s: start_page(s) and visible(saved)(s))
        keys('Tab', 'Return')
        wait_for('Form browser guide', lambda s: not start_page(s) and
                 page_color(s, (236, 242, 251)) > 15000)
        keys('ctrl+bracketleft')
        wait_for('Form browser back', start_page)
        # Drive the actual packaged form through the guest keyboard. Only
        # the preview listener applies the mint fill. The green ticket then
        # requires a new document, with a separate query disclosure handler.
        keys('Tab', 'Tab', 'Tab', 'Return')
        wait_for('sighting form', lambda s: not start_page(s) and
                 page_color(s, (237, 244, 255)) > 1400)
        keys(*(['Tab'] * 6), 'space', 'Tab', 'space')
        wait_for('scripted note preview', lambda s: page_color(s, (222, 246, 237)) > 7500)
        keys('Tab', 'Return')
        wait_for('GET result card', lambda s: page_color(s, (19, 77, 67)) > 30000)
        keys('Tab', 'Tab', 'Return')
        wait_for('show result query', lambda s: page_color(s, (236, 242, 251)) > 9000)
        keys('shift+Tab', 'Return')
        wait_for('Start from card', start_page)
        keys('alt+q')
        wait_for('close browser', lambda s: visible(saved)(s) and not start_page(s))
        keys('alt+2')
        wait_for('workspace two', lambda s: not visible(saved)(s))
        keys('alt+Return')
        wait_for('second terminal', terminal)
        check('Form checker', 'form --check /double.form')
        # Stock interactive Lynx in Foot, not a screenshot of a printed URL.
        # Observe only this test PTY inside the disposable guest. Create both
        # pages before recording, so the typed commands cannot satisfy the test.
        check('Lynx local start page', "lynx -dump | grep -Fq 'Desktop shortcuts'")
        index, article = secrets.token_hex(8), secrets.token_hex(8)
        check('local web pages',
              f"echo '<a href=next.html>{index}</a>' >/tmp/start.html && "
              f"echo '<h1>{article}</h1>' >/tmp/next.html && "
              "lynx -dump /tmp/start.html | grep -q next.html")
        first, second, previous, shell = color(), color(), color(), color()

        def watcher(token, rgb):
            # Lynx can leave the cursor at the right side of the status
            # line. Paint on a known empty row, not relative to that cursor.
            # Require the most recent page, not just any earlier match in
            # the transcript. In particular Left must render the index again.
            return (f'while [[ $(grep -aoE "{index}|{article}" /tmp/render 2>/dev/null | tail -1) != {token} ]]; '
                    'do (( SECONDS < limit )) || exit 1; sleep .1; done; '
                    + r"printf '\e[4;1H'; " + marker(rgb) + '; ')

        enter('(limit=$((SECONDS+90)); ' + watcher(index, first) + watcher(article, second) +
              watcher(index, previous) + ') & '
              "script -qefc 'lynx /tmp/start.html' /tmp/render && "
              f'grep -aq {article} /tmp/render && ' + marker(shell))
        wait_for('interactive Lynx index', visible(first))
        keys('Return')
        wait_for('interactive Lynx relative link', visible(second))
        keys('Left')
        wait_for('Lynx back to local index', visible(previous))
        keys('q', 'y')
        wait_for('Lynx returned to the shell', visible(shell))
        # Probe only the local repository, never a network address.
        check('no remotes or Git transports',
              'remotes=$(git remote) && [[ -z $remotes ]] && ! git ls-remote . 2>/tmp/denied && '
              "grep -q 'transport .* not allowed' /tmp/denied")
        keys('alt+1')
        wait_for('original shell', visible(saved))
        enter('exit 0')
        self.assertEqual(window.wait(timeout=15), 0, window.stderr.read()[-2000:])
        return saved

    def test_input(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            image = live.stage(Path(tmp).resolve())
            self.assertLess(image.stat().st_size, 1 << 30)
            root = image.parent / 'root'
            self.assertFalse((root / 'usr/bin/save').exists())
            git = live.session.public(Path('/usr/bin/git'))
            lynx = live.session.public(Path('/usr/bin/lynx'))
            self.assertTrue((root / 'usr/bin/lynx').read_bytes() == lynx.read_bytes())
            self.assertEqual((root / 'etc/lynx.lss').read_bytes(), b'')
            self.assertTrue((root / 'usr/bin/git').read_bytes() == git.read_bytes())
            self.assertFalse((root / 'etc/gitconfig').exists())
            self.assertFalse((root / 'usr/lib/git-core').exists())
            templates = root / 'usr/share/git-core/templates'
            self.assertEqual({str(p.relative_to(templates)) for p in templates.rglob('*') if p.is_file()},
                             {'description', 'info/exclude'})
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
