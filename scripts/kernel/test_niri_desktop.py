"""Exercise the GTK window on its own private host Xvfb, never the user's display."""
import argparse
from contextlib import contextmanager
import io
import os
from pathlib import Path
import re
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

    def test_cold_checkpoint(self):
        """No GUI, host Git environment, user data or network grant."""
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            self._checkpoint(Path(tmp).resolve())

    def _checkpoint(self, work):
        store = work / 'store'
        store.mkdir(mode=0o700)
        save = work / 'save'
        save.write_text(live.SAVE)
        save.chmod(0o700)
        args = [live.boot.KERNEL, '--kvm', '--report', '--cpus', '1', '--memory', '1024',
                '--ticks', '4500', '--wall-ms', '45000', '--output-bytes', '65536',
                '--file', '/usr/bin/preview', live.PREVIEW / 'serve.tcl',
                '--file', '/usr/lib/tcl8.6/init.tcl', live.PREVIEW / 'init.tcl',
                '--file', '/usr/bin/save', save, '--file', '/usr/bin/form',
                Path(__file__).resolve().parents[2] / 'form']
        for name in ('bin/bash', 'bin/git', 'bin/sync', 'bin/cat',
                     'bin/tclsh', 'bin/dd', 'bin/mv', 'bin/curl',
                     'share/git-core/templates/description', 'share/git-core/templates/info/exclude'):
            path = Path('/usr') / name
            public = path.resolve(strict=True)
            st = public.stat()
            self.assertTrue(public.is_relative_to('/usr') and public.is_file() and st.st_uid == 0
                            and st.st_mode & 4 and not st.st_mode & 0o6022, path)
            args.extend(('--elf' if name.startswith('bin/') else '--file', path, public))
        git = '\n'.join(s for s in live.TERMINAL.splitlines() if s.startswith('export GIT_'))
        self.assertIn('export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=\n', git)

        def boot(commands, status, volume=store):
            script = f'set -eu\n{git}\nexport GIT_OPTIONAL_LOCKS=0 GIT_PAGER=\ncd /persist\n{commands}'
            reply = subprocess.run([*args, '--volume', live.volume_dir(volume), '--', '/usr/bin/bash',
                                    '--noprofile', '--norc', '-c', script], cwd=work, env=live.boot.ENV,
                                   input=b'', capture_output=True, timeout=55)
            self.assertEqual(reply.returncode, status, (reply.stdout, reply.stderr))
            if status == 126:
                self.assertEqual(reply.stdout, b'')
                self.assertEqual(reply.stderr.strip(), b'form-kernel: invalid supervisor or archive')
                return
            self.assertEqual(reply.stderr, b'')
            trailer = f'\nForm Kernel: exit {status:#x} \n'.encode()
            self.assertTrue(reply.stdout.startswith(live.boot.BANNER) and reply.stdout.endswith(trailer))
            return reply.stdout[len(live.boot.BANNER):-len(trailer)].decode('ascii')

        def stage(path, data):
            with path.open('xb') as f:
                os.fchmod(f.fileno(), 0o600)
                f.write(data)

        tag = secrets.token_hex(12)
        start = f'# desk {tag}\nregisters left right total\ntotal = left + right\n'
        law = '\ntheorem checkpoint : out2 = in0 + in1'
        base = start + law + ' by affine\n'
        edit = start + 'total = total + left\n' + law + ' + in0 by affine\n'
        broken = edit.replace('total + left', 'total + right')
        checked = 'checked checkpoint by affine\n'

        def commit(text, subject):
            return f'''printf '%s' '{text}' >desk.form
form --check --kind rows desk.form
git add desk.form
git commit -q -m {subject}
git log -1 --format=%H
'''

        oid = r'([a-f0-9]{40}|[a-f0-9]{64})\n'
        seed = boot('git init -q project\ncd project\n' + commit(base, 'initial'), 0)
        first = re.fullmatch(checked + oid, seed)
        self.assertIsNotNone(first, seed)
        image = store / 'form.volume'
        old = image.read_bytes()
        self.assertIn(base.encode(), old)
        # No host listener or TCP grant. Only retry connection refusal during
        # startup. Check status, peer and exact bytes (including final LF) on
        # the host, without supplying either version to the cold boot.
        preview = r'''preview desk.form >/tmp/preview &
server=$!
trap 'kill "$server"; wait "$server" || :' EXIT
fetch() {
    curl -q -s --noproxy '*' --max-time 3 --retry 2 --retry-connrefused \
        -w '%{response_code} %{remote_ip}:%{remote_port}\n' "http://127.0.0.1:8080/$1"
}
fetch desk.form
'''
        ok = '200 127.0.0.1:8080\n'
        missing = 'not found\n404 127.0.0.1:8080\n'
        # The progress note follows Git's last possible implicit sync. Only
        # save can publish it: a nonzero exit must discard the dirty draft.
        output = boot('cd project\n' + commit(edit, 'edited') + f'''printf temporary >/tmp/transient
echo {tag} >/persist/progress
save
{preview}echo unsaved >/persist/progress
printf '%s' '{broken}' >next.form
fetch next.form
mv next.form desk.form
fetch desk.form
echo unsaved >draft
if failure=$(form --check --kind rows desk.form 2>&1); then exit 41; else rc=$?; fi
[[ -s draft && $(</persist/progress) == unsaved && $rc == 1 && $failure == 'theorem checkpoint failed' ]]
exit 23
''', 23)
        saved = 'Saved /persist. Other directories and unsaved editor buffers are not included.\n'
        second = re.fullmatch(checked + oid + re.escape(saved + edit + ok + missing + broken + ok), output)
        self.assertIsNotNone(second, output)
        self.assertNotEqual(first[1], second[1])
        current = image.read_bytes()
        self.assertIn(edit.encode(), current)
        self.assertNotIn(broken.encode(), current)

        # A whole valid, older stage is more convincing than junk. Supply
        # neither answer nor Git ID on the cold boot. Do not commit on exit.
        pending = store / 'form.pending'
        stage(pending, old)
        cold = '''cat progress
cd project
[[ ! -e draft && ! -e /tmp/transient && $(git branch --show-current) == main ]]
git fsck --no-progress
state=$(git status --porcelain)
[[ -z $state ]]
git log --format='%H %s'
git cat-file blob HEAD^:desk.form
git cat-file blob HEAD:desk.form
cat desk.form
form --check --kind rows desk.form
''' + preview + 'exit 24\n'
        self.assertEqual(boot(cold, 24), f'{tag}\n{second[1]} edited\n{first[1]} initial\n'
                         + base + edit + edit + checked + edit + ok)
        self.assertFalse(os.path.lexists(pending))
        self.assertEqual(image.read_bytes(), current)
        bad = work / 'corrupt'
        bad.mkdir(mode=0o700)
        damaged = bytearray(current)
        damaged[current.index(edit.encode()) + 2] ^= 1
        stage(bad / image.name, damaged)
        stage(bad / pending.name, old)
        boot(cold, 126, bad)
        self.assertEqual((bad / image.name).read_bytes(), damaged)
        self.assertEqual((bad / pending.name).read_bytes(), old)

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
                  ' && state=$(git status --porcelain) && [[ -z $state ]] && form --check --kind rows double.form')
            check('interactive log and guest-local author and committer',
                  "git log --oneline && [[ $(git log -1 --format='%an:%ae:%cn:%ce') == "
                  "'Form Offline:offline@localhost:Form Offline:offline@localhost' ]]")
            enter('git cat-file blob HEAD:double.form >/tmp/committed && '
                  '[[ $(</tmp/committed) == "$(<double.form)" ]] && read -r tag rgb </tmp/committed && ' + paint)
            wait_for('cold reopen of the edited blob and working file', visible(saved))
            # Serve the restored worktree, not a supplied answer or a copy
            # from the first boot. A second Foot checks the exact Git blob.
            enter('preview double.form')
            keys('alt+2')
            wait_for('preview workspace switch', lambda s: not visible(saved)(s))
            keys('alt+Return')
            wait_for('preview client terminal', terminal)
            url = 'http://127.0.0.1:8080/double.form'
            get = f"curl -q -fsS --noproxy '*' --max-time 3 {url}"
            check('cold HTTP copy matches HEAD and checks in Form',
                  get + ' -o /tmp/read.form && oid=$(git hash-object /tmp/read.form) && '
                  '[[ $oid == $(git rev-parse HEAD:double.form) ]] && form --check --kind rows /tmp/read.form')
            keys('alt+1')
            wait_for('back to preview server', visible(saved))
            keys('ctrl+c')
            check('stopped preview refuses connections',
                  get + ' >/dev/null 2>&1; [[ $? == 7 ]]')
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
        check('commit the checked edit',
              'form --check --kind rows double.form && git add double.form && git commit -m edited')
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
        check('Form checker', 'form --check --kind rows /double.form')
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
            self.assertFalse((root / 'usr/bin/play').exists())
            for name in ('tclsh', 'curl', 'dd'):
                path = Path('usr/bin') / name
                self.assertTrue((root / path).read_bytes() == live.session.public(Path('/') / path).read_bytes())
            self.assertEqual((root / 'lib64').readlink(), Path('usr/lib'))
            self.assertTrue((root / 'usr/lib/libtcl8.6.so').is_file())
            for target, source, mode in [('usr/bin/preview', 'serve.tcl', 0o755),
                                         ('usr/lib/tcl8.6/init.tcl', 'init.tcl', 0o644)]:
                self.assertEqual((root / target).read_bytes(), (live.PREVIEW / source).read_bytes())
                self.assertEqual((root / target).stat().st_mode & 0o777, mode)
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
            for data, expected in [(b'', 0), (live.EVENT.pack(3, 0, live.WIDTH, 4), 65),
                                   (live.niri_web._frame(b'ungranted'), 65), (b'\x01', 65)]:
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

    def test_smooth_scroll(self):
        wheel = live.Wheel()
        self.assertEqual(wheel.smooth(.5, -.25), ())
        self.assertEqual(wheel.smooth(.75, -1), (4, 7))
        self.assertEqual(wheel.smooth(-1.25, 2.25), (5, 5, 6))
        self.assertEqual(wheel.smooth(.75, -.75), ())
        self.assertEqual(wheel.smooth(0, 0), ())  # end of gesture
        self.assertEqual(wheel.smooth(.5, -.5), ())
        self.assertEqual(wheel.smooth(float('nan'), 1), ())
        self.assertEqual(wheel.smooth(-1e20, 1e20), (5,) * 8 + (6,) * 8)

    def test_decoder(self):
        def strip(y, rows, payload):
            return live.STRIP.pack(y, rows, len(payload)) + payload

        screen = live.Screen()
        with self.assertRaises(ValueError):
            screen.feed(strip(0, 1, zlib.compress(bytes(live.STRIDE))))
        initial = strip(0, live.HEIGHT, zlib.compress(bytes(live.HEIGHT * live.STRIDE)))
        change = strip(3, 1, zlib.compress(b'x' * live.STRIDE))
        sound = strip(live.niri_audio.TAG, 0, b'\x01\x02\x03\x04')
        screen = live.Screen()
        screen.feed(initial)
        with self.assertRaisesRegex(ValueError, 'ungranted'):
            screen.feed(sound)
        sink = io.BytesIO()
        screen = live.Screen(audio=sink)
        damage = []
        screen.on_damage = lambda *rect: damage.append(rect)
        for chunk in [initial[:2], initial[2:-5], initial[-5:] + sound[:-1], sound[-1:] + change]:
            screen.feed(chunk)
        self.assertEqual(sink.getvalue(), sound[-4:])
        self.assertEqual(screen.frames, 2)
        self.assertEqual(screen.pixels.count(b'x'), live.STRIDE)
        for bad in [strip(live.HEIGHT, 1, b'x'), strip(0, 0, b'x'), strip(0, 1, b'x' * 20000),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE + 1))),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE)) + b'x'),
                    strip(0, 1, zlib.compress(bytes(live.STRIDE))[:-1])]:
            screen.pending.clear()
            with self.assertRaises(ValueError):
                screen.feed(bad)
        self.assertEqual(damage, [(0, 0, live.WIDTH, live.HEIGHT), (0, 3, live.WIDTH, 1)])


if __name__ == '__main__':
    unittest.main()
