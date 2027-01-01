"""Open a disposable Form KVM Niri session in a local window (untrusted test tool)."""
import argparse
from contextlib import contextmanager
import math
import os
from pathlib import Path
import stat
import struct
import subprocess
import sys
import tempfile
import time
import zlib

from browser_guest import stage_browser
import niri_audio
import niri_style
import niri_web
import test_distro_boot as boot
import test_niri_session as session

# Match a 2880x1800 XPS at 1.6x in logical pixels. Winit creates a
# 1280x800 logical X11 window, independent of the private Xvfb screen.
WIDTH, HEIGHT = 1800, 1125
STRIDE = WIDTH * 4
STRIP = struct.Struct('<HHI')
EVENT = struct.Struct('<BBHH')
KDL = session.KDL + niri_style.LAYOUT
PREVIEW = Path(__file__).resolve().parents[1] / 'xps/preview'
TERMINAL = r'''set -eu
export JCODE_NO_TELEMETRY=1 JCODE_NO_UPDATE=1 LANG=C.UTF-8 EDITOR=nano
export LYNX_CFG=/etc/lynx.cfg LYNX_LSS=/etc/lynx.lss
export GIT_CONFIG_NOSYSTEM=1 GIT_CONFIG_GLOBAL=/dev/null GIT_ALLOW_PROTOCOL=
export GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=init.defaultBranch GIT_CONFIG_VALUE_0=main
export GIT_AUTHOR_NAME='Form Offline' GIT_AUTHOR_EMAIL=offline@localhost
export GIT_COMMITTER_NAME="$GIT_AUTHOR_NAME" GIT_COMMITTER_EMAIL="$GIT_AUTHOR_EMAIL"
export PS1='\[\e[96m\]form\[\e[0m\]:\w\$ '
printf '\033[96mForm KVM\033[m   Niri / Waybar / Foot    \033[93moffline\033[m\n'
if [[ -x /usr/bin/save && -d /persist ]]; then
    cd /persist
    printf 'Type save to checkpoint /persist. Home is temporary.\n'
else
    cd "$HOME"
    printf 'Temporary home. Try nano hello.txt or form --check --kind rows /double.form\n'
fi
printf 'Git: local main, %s <%s>. Local: lynx page.html, preview note.txt.\n' "$GIT_AUTHOR_NAME" "$GIT_AUTHOR_EMAIL"
if [[ -x /usr/bin/play ]]; then
    printf 'Playback: play FILE.raw (48 kHz stereo signed 16-bit LE, up to 60s).\n'
fi
printf '\033[92mAlt+\033[m Enter terminal   J Jcode   B help   W browser   1/2 workspace   F maximize   R resize   Space overview\n'
printf 'Type exit 0 in the first shell to end the session.\n\n'
exec /usr/bin/bash --noprofile --norc -i
'''
# Give sync a path: a bare sync cannot report a failed volume commit.
# Only package this command for a granted volume, not a guest-created
# directory named /persist. No marker file is needed in the user's tree.
SAVE = r'''#!/usr/bin/bash
if (( $# )); then
    echo 'Usage: save (checkpoints all of /persist)' >&2
    exit 64
fi
if [[ -d /persist ]] && /usr/bin/sync /persist; then
    echo 'Saved /persist. Other directories and unsaved editor buffers are not included.'
else
    echo 'Could not confirm a /persist snapshot. Check the volume and space limit.' >&2
    exit 1
fi
'''
TRIAL = f'''xtest=+extension
export WINIT_X11_SCALE_FACTOR={WIDTH / 1280}
export QT_QPA_PLATFORM=wayland QT_WAYLAND_DISABLE_WINDOWDECORATION=1
export SDL_VIDEODRIVER=wayland
''' + session.START.replace('1280x800', f'{WIDTH}x{HEIGHT}') + r'''
start_foot --title='Foot / session' /usr/bin/bash /terminal
start_bar
for ((i=0; i<300; i++)); do
    kill -0 "$client" "$wm" "$bar"
    if [[ -s /tmp/source ]] && read -r line </tmp/source &&
       [[ $line == *'>one</span>'*'"tooltip": "one: 1 windows"}' ]] &&
       [[ $(niri msg --json focused-window) == *'"app_id":"foot"'* ]] &&
       [[ $(niri msg layers) == *'Namespace: "waybar"'* ]]; then break; fi
    sleep .1
done
((i < 300)) || exit 51
/display-probe & probe=$!
status=0
wait -n -p done "$probe" "$client" "$bar" "$wm" || status=$?
case $done in
    "$client") client=; kill "$probe"; wait "$probe" ;;
    "$probe") kill "$client"; wait "$client" || :; client= ;;
    *) exit 57 ;;
esac
probe=
kill "$bar"; wait "$bar" || :; bar=
''' + session.QUIT + 'exit "$status"\n'


def stage(work, *, persistent=False, audio=False, web=False):
    if web and persistent:
        raise ValueError('HTTPS import requires a disposable desktop')
    root = work / 'root'
    root.mkdir()
    tools = 'nano git lynx script ls cp mv rm grep sed stty clear less head tail touch uname id find wc tclsh curl dd'.split()
    if persistent:
        tools.append('sync')
    session.stage_session(root,
        tools=tools,
        libs=('libXtst.so.6', 'libXdamage.so.1', 'libz.so.1'),
        assets=('/usr/share/terminfo/f/foot', '/usr/share/terminfo/x/xterm-256color',
                '/usr/share/git-core/templates/description', '/usr/share/git-core/templates/info/exclude'))
    stage_browser(root)
    niri_style.stage(root, persistent)
    # No startup listener or host Tcl packages. Both desktops use exactly
    # the same guest-only command and curl can only reach guest loopback.
    if not (root / 'usr/lib/libtcl8.6.so').is_file():
        raise ValueError('expected Tcl 8.6 for the offline preview')
    init = root / 'usr/lib/tcl8.6/init.tcl'
    init.parent.mkdir()
    init.write_bytes((PREVIEW / 'init.tcl').read_bytes())
    init.chmod(0o644)
    preview = root / 'usr/bin/preview'
    preview.write_bytes((PREVIEW / 'serve.tcl').read_bytes())
    preview.chmod(0o755)
    # Use a guest-only start page and config, never the host browser profile.
    (root / 'etc/lynx.cfg').write_text('STARTFILE:file://localhost/usr/share/form-help/index.html\n'
                                       'ACCEPT_ALL_COOKIES:FALSE\n')
    (root / 'etc/lynx.lss').touch()
    example = Path(__file__).resolve().parents[2] / 'examples/double.form'
    (root / 'double.form').write_bytes(example.read_bytes())
    (root / 'trial.kdl').write_text(KDL)
    (root / 'trial').write_text(TRIAL)
    hint = "echo 'Host Ctrl+Alt+H: import a page. Then use lynx /tmp/web.html.'\n" if web else ''
    (root / 'terminal').write_text(hint + TERMINAL)
    if persistent:
        save = root / 'usr/bin/save'
        save.write_text(SAVE)
        save.chmod(0o755)
    if audio:
        niri_audio.stage(root, work, boot.ENV)
    subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror',
                    *(['-DNIRI_AUDIO'] if audio else []), *(['-DNIRI_WEB'] if web else []),
                    f'-DWIDTH={WIDTH}', f'-DHEIGHT={HEIGHT}',
                    Path(__file__).with_name('niri_desktop_probe.c').resolve(),
                    '-o', root / 'display-probe', '-lXtst', '-lXdamage', '-lX11', '-lz'],
                   env=dict(boot.ENV, TMPDIR=str(work)), cwd=work, check=True, timeout=30)
    image = work / 'desktop.cpio'
    boot.archive(root, image)
    return image


class Screen:
    """Incremental decoder. Never let the VM choose a surface size or a codec."""
    def __init__(self, audio=None):
        self.audio = audio
        self.on_damage = None
        self.pixels = bytearray(HEIGHT * STRIDE)
        self.pending = bytearray()
        self.frames = 0

    def feed(self, data):
        self.pending.extend(data)
        while len(self.pending) >= STRIP.size:
            y, rows, size = STRIP.unpack_from(self.pending)
            if y == niri_audio.TAG:
                if not niri_audio.consume(self.pending, self.frames, self.audio):
                    break
                continue
            if (not rows or y + rows > HEIGHT or (not self.frames and rows != HEIGHT)
                    or not 0 < size <= rows * STRIDE + 8192):
                raise ValueError('invalid display strip')
            end = STRIP.size + size
            if len(self.pending) < end:
                break
            stream = zlib.decompressobj()
            pixels = stream.decompress(self.pending[STRIP.size:end], rows * STRIDE + 1)
            if not stream.eof or stream.unused_data or len(pixels) != rows * STRIDE:
                raise ValueError('invalid display payload')
            self.pixels[y * STRIDE:(y + rows) * STRIDE] = pixels
            del self.pending[:end]
            self.frames += 1
            if self.on_damage:
                self.on_damage(0, y, WIDTH, rows)


class Wheel:
    """Accumulate a GTK smooth gesture into the guest's discrete X11 buttons."""
    def __init__(self):
        self.x = self.y = 0.0

    def smooth(self, dx, dy):
        if not (math.isfinite(dx) and math.isfinite(dy)) or not (dx or dy):
            self.x = self.y = 0.0
            return ()
        x = min(8, max(-8, self.x + dx))
        y = min(8, max(-8, self.y + dy))
        self.x, self.y = x - int(x), y - int(y)
        return (4 if y < 0 else 5,) * abs(int(y)) + (6 if x < 0 else 7,) * abs(int(x))


class Desktop:
    def __init__(self, guest, writer, audio=None):
        self.guest = guest
        self.writer = writer
        self.screen = Screen(audio)
        self.events = bytearray()
        self.log = b''
        for pipe in (guest.stdout, guest.stderr):
            os.set_blocking(pipe.fileno(), False)

    def send(self, kind, code, x=0, y=0):
        if not self.writer.closed and len(self.events) < 65536:
            self.events.extend(EVENT.pack(kind, code, x, y))

    def pump(self):
        if len(self.events) >= 65536:
            raise BufferError('desktop input queue full')
        if self.events and not self.writer.closed:
            try:
                n = self.writer.write(self.events)
                if n:
                    del self.events[:n]
            except BrokenPipeError:
                self.writer.close()
        for _ in range(8):
            output = self.guest.stdout.read(65536)
            if not output:
                break
            self.screen.feed(output)
        err = self.guest.stderr.read(65536)
        if err:
            self.log = (self.log + err)[-8192:]
        if output == b'' and err == b'' and self.guest.poll() is not None:
            if self.screen.pending or (not self.screen.frames and self.guest.returncode == 0):
                raise ValueError('incomplete display strip')
            return self.guest.returncode
        return None


def volume_dir(value):
    """Only a dedicated directory, not the user's home or an arbitrary tree."""
    path = Path(value)
    try:
        st = path.lstat()
        if (path.is_absolute() and stat.S_ISDIR(st.st_mode) and stat.S_IMODE(st.st_mode) == 0o700
                and st.st_uid == os.getuid() and path.resolve(strict=True) == path and path != Path.home()
                and _workspace_files(path)):
            return path
    except OSError:
        pass
    raise argparse.ArgumentTypeError('use an absolute, dedicated, user-owned 0700 directory without symlinks')


def _workspace_files(path):
    # Vault validates the commit, locks the directory and discards an old
    # staging file. Never open, rename or remove either file in the viewer.
    names = set()
    for item in path.iterdir():
        if item.name not in ('form.volume', 'form.pending'):
            return False
        st = item.lstat()
        if (not stat.S_ISREG(st.st_mode) or stat.S_IMODE(st.st_mode) != 0o600 or
                st.st_uid != os.getuid() or st.st_nlink != 1 or st.st_size > (64 << 20) + 24):
            return False
        names.add(item.name)
    return not names or 'form.volume' in names


@contextmanager
def launch(image, volume=None, *, audio=None):
    input_limit = (16 << 20) // EVENT.size * EVENT.size
    cmd = [boot.KERNEL, '--kvm', '--memory', '3072', '--ticks', '360000', '--wall-ms', '3600000',
           '--input-bytes', str(input_limit), '--output-bytes', '536870912', '--initramfs', image]
    if volume is not None:
        cmd.extend(['--volume', volume])
    cmd.extend(['--', '/init'])
    reader, writer = os.pipe2(os.O_NONBLOCK)
    with os.fdopen(reader, 'rb', buffering=0) as source, os.fdopen(writer, 'wb', buffering=0) as sink:
        with subprocess.Popen(cmd, cwd=image.parent, env=boot.ENV, stdin=source,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0) as guest:
            source.close()
            try:
                yield Desktop(guest, sink, audio)
            finally:
                if guest.poll() is None:
                    guest.kill()


def viewer(desktop, persistent, web=None):
    from niri_gl import Presenter
    import gi
    gi.require_version('Gtk', '3.0')
    gi.require_version('Gdk', '3.0')
    from gi.repository import Gdk, GLib, Gtk

    title = 'Form KVM | Niri | offline | ' + ('/persist workspace' if persistent else 'temporary')
    if desktop.screen.audio is not None:
        title += ' | playback'
    window = Gtk.Window(title=title + ' | booting')
    window.set_default_size(WIDTH, HEIGHT)

    def on_status(text):
        status = f' | {web.status}' if web else ''
        suffix = '' if desktop.screen.frames else ' | booting'
        window.set_title(f'{title}{status} | {text}{suffix}')

    presenter = Presenter(desktop.screen.pixels, WIDTH, HEIGHT, on_status)
    desktop.screen.on_damage = presenter.damage
    canvas = presenter.widget
    window.add(canvas)
    placement = presenter.placement
    keys, buttons = set(), set()
    wheel = Wheel()
    shortcut = None
    pointer = (0, 0)
    closing = None
    result = None
    error = None

    def key(widget, event):
        nonlocal shortcut
        code = event.hardware_keycode  # Linux evdev + 8, guest XKB us
        down = event.type == Gdk.EventType.KEY_PRESS
        if code == shortcut:
            if not down:
                shortcut = None
            return True
        chord = Gdk.ModifierType.CONTROL_MASK | Gdk.ModifierType.MOD1_MASK
        if (web and down and code not in keys and desktop.screen.frames and closing is None
                and event.state & chord == chord and Gdk.keyval_to_lower(event.keyval) == Gdk.KEY_h):
            shortcut = code
            web.request()
            on_status(presenter.status)
            return True
        if 8 <= code <= 255 and down != (code in keys):
            (keys.add if down else keys.discard)(code)
            desktop.send(1 if down else 2, code)
        return True

    def mouse(widget, event):
        nonlocal pointer
        scale, x, y = placement()
        px, py = (event.x - x) / scale, (event.y - y) / scale
        if not buttons and not (0 <= px < WIDTH and 0 <= py < HEIGHT):
            return
        pointer = (max(0, min(WIDTH-1, int(px))), max(0, min(HEIGHT-1, int(py))))
        if event.type == Gdk.EventType.MOTION_NOTIFY:
            desktop.send(3, 0, *pointer)
        elif event.type == Gdk.EventType.SCROLL:
            if event.direction == Gdk.ScrollDirection.SMOOTH:
                ok, dx, dy = event.get_scroll_deltas()
                codes = wheel.smooth(dx, dy) if ok else ()
            else:
                code = {Gdk.ScrollDirection.UP: 4, Gdk.ScrollDirection.DOWN: 5,
                        Gdk.ScrollDirection.LEFT: 6, Gdk.ScrollDirection.RIGHT: 7}.get(event.direction)
                codes = (code,) if code else ()
            for code in codes:
                desktop.send(4, code, *pointer)
                desktop.send(5, code, *pointer)
        elif event.type in (Gdk.EventType.BUTTON_PRESS, Gdk.EventType.BUTTON_RELEASE):
            down = event.type == Gdk.EventType.BUTTON_PRESS
            if 1 <= event.button <= 3 and down != (event.button in buttons):
                (buttons.add if down else buttons.discard)(event.button)
                desktop.send(4 if down else 5, event.button, *pointer)
        return True

    def release(widget, event):
        nonlocal shortcut
        shortcut = None
        wheel.smooth(0, 0)
        while keys:
            desktop.send(2, keys.pop())
        while buttons:
            desktop.send(5, buttons.pop(), *pointer)

    def close(widget, event):
        nonlocal closing
        if closing is None:
            if web:
                web.cancel()
            desktop.writer.close()
            closing = time.monotonic() + 10
            window.hide()
        return True

    def update():
        nonlocal result, error
        try:
            if closing is not None and time.monotonic() > closing:
                raise TimeoutError('guest did not stop on display close')
            before = desktop.screen.frames
            if web and closing is None and not desktop.writer.closed:
                status = web.status
                web.pump(desktop.events)
                if web.status != status:
                    on_status(presenter.status)
            presenter.flush()
            result = desktop.pump()
            if not before and desktop.screen.frames:
                on_status(presenter.status)
                # Niri already composites a cursor into the guest pixels.
                canvas.get_window().set_cursor(Gdk.Cursor.new_for_display(
                    canvas.get_display(), Gdk.CursorType.BLANK_CURSOR))
            if result is None:
                return True
        except Exception as exc:
            error = exc
        Gtk.main_quit()
        return False

    window.connect('delete-event', close)
    window.connect('focus-out-event', release)
    for signal in ('key-press-event', 'key-release-event'):
        window.connect(signal, key)
    canvas.add_events(Gdk.EventMask.POINTER_MOTION_MASK | Gdk.EventMask.BUTTON_PRESS_MASK |
                      Gdk.EventMask.BUTTON_RELEASE_MASK | Gdk.EventMask.SCROLL_MASK |
                      Gdk.EventMask.SMOOTH_SCROLL_MASK)
    for signal in ('motion-notify-event', 'button-press-event', 'button-release-event', 'scroll-event'):
        canvas.connect(signal, mouse)
    window.show_all()
    GLib.timeout_add(8, update)
    Gtk.main()
    window.destroy()
    if error:
        raise error
    if result != 0:
        print(f'Form guest status {result}', file=sys.stderr)
        if not desktop.screen.frames:
            print(repr(desktop.log[-1200:]), file=sys.stderr)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument('--audio', action='store_true',
                        help='allow guest PCM playback through host PipeWire (no capture)')
    grants = parser.add_mutually_exclusive_group()
    grants.add_argument('--https', type=niri_web.public_root, metavar='https://HOST/',
                        help='allow Ctrl+Alt+H to import one public root into /tmp/web.html via a separate VM')
    grants.add_argument('--volume', type=volume_dir, metavar='DIR',
                        help='store /persist in a dedicated private 0700 directory (default: disposable)')
    options = parser.parse_args()
    if os.geteuid() == 0:
        parser.error('run this tool as an ordinary user')
    if not os.getenv('DISPLAY') and not os.getenv('WAYLAND_DISPLAY'):
        parser.error('a local graphical session is required for the GTK window')
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        persistent = options.volume is not None
        image = stage(Path(tmp).resolve(), persistent=persistent, audio=options.audio,
                      web=options.https is not None)
        with niri_audio.playback(options.audio) as audio, niri_web.Web(options.https) as web:
            with launch(image, options.volume, audio=audio) as desktop:
                return viewer(desktop, persistent, web)


if __name__ == '__main__':
    sys.exit(main())
