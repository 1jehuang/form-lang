"""Compare an offline Niri session on isolated Linux and inside one Form VM.

All IPC sockets, the software display, the PTY and the scripted Jcode tool
service are local to the image. Never bind the host display, bus or home.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import secrets
import shutil
import subprocess
import tempfile
import sys
import unittest

import test_distro_boot as boot
import test_jstack_image as agent
from test_displayapp import ASSETS, XKB

CONFIG = '''{
  "layer": "top", "position": "top", "height": 40,
  "modules-left": ["custom/workspaces"],
  "custom/workspaces": {"exec": "/feed", "return-type": "json", "format": "{}"}
}'''
STYLE = '''* { font-family: "Liberation Sans"; font-size: 18px; }
window#waybar { background: #123456; color: white; }'''
FEED = r'''#!/usr/bin/bash
set -eu
/usr/lib/jstack/waybar/niri-workspaces | while IFS= read -r line; do
    source_line=$line
    echo "$line" >&2
    if [[ $line == *'"tooltip": "one: 1 windows"}' ]]; then
        if [[ $line == *'>one</span>'* ]]; then
            first=$line
        elif [[ ${FREEZE:-} && ${first:-} ]]; then
            line=$first
        fi
    fi
    printf '%s\n' "$line"
    printf '%s\n' "$source_line" >/tmp/source
done
'''
KDL = '''animations { off; }
xwayland-satellite { off; }
hotkey-overlay { skip-at-startup; }
workspace "one"
workspace "two"
'''
INIT = r'''#!/bin/sh
exec /usr/bin/env -i PATH=/usr/bin LC_ALL=C HOME=/tmp/home XAUTHORITY=/auth \
    XDG_CONFIG_HOME=/tmp/config XDG_CACHE_HOME=/tmp/cache XDG_DATA_HOME=/tmp/data \
    XDG_STATE_HOME=/tmp/state XDG_RUNTIME_DIR=/tmp/run FONTCONFIG_FILE=/fonts.conf \
    LIBGL_ALWAYS_SOFTWARE=1 GALLIUM_DRIVER=softpipe WINIT_UNIX_BACKEND=x11 \
    /usr/bin/bash /trial "$@"
'''
TERMINAL = r'''set -eu
trap 'echo $? >/tmp/term-status' EXIT
test -t 0 && test -t 1 || exit 1
cd /tmp
export JCODE_NO_TELEMETRY=1 JCODE_NO_UPDATE=1 TERM=dumb LANG=C
export LMSTUDIO_BASE_URL=http://127.0.0.1:1234/v1 LMSTUDIO_API_BASE=http://127.0.0.1:1234/v1
printf '\033[1;36mNiri   /   Jstack Waybar + Foot\033[m\n\n'
form --version
jcode --version
echo
echo 'Jcode tool job (offline test provider)'
help=$(jcode run --help)
job=/tool
if [[ $help != *--no-serverless* ]]; then job=/older; fi
/bin/sh -e "$job" >/tmp/response 2>/tmp/joberr
reply=$(</tmp/response)
[[ $reply == *'FORM GUEST'* ]]
# The tool, not the image, must have compiled and linked a working program.
echo 'Build and run: /probe.form'
./unit
result="Foot PTY: $((6 * 7 - $1))"
printf '\n%s\n\033]2;%s\007' "$result" "$result"
'''
FOOT = r'''LC_ALL=C.UTF-8 XCOMPOSEFILE=/empty TMPDIR=/tmp \
    exec foot -c /empty -o 'font=Liberation Mono:size=14' -o workers=1 \
    -o tweak.max-shm-pool-size-mb=0 -o csd.preferred=none "$@"
'''
START = r'''set -eu
umask 077
mkdir "$HOME" "$XDG_CONFIG_HOME" "$XDG_CACHE_HOME" "$XDG_DATA_HOME" "$XDG_STATE_HOME" "$XDG_RUNTIME_DIR"
mkdir -m 1777 /tmp/.X11-unix
cleanup() {
    set +e
    for pid in ${probe:-} ${bar:-} ${client:-} ${wm:-} "$x"; do kill "$pid"; wait "$pid"; done
    for f in /tmp/joberr /tmp/bar.log /tmp/niri.log; do
        if [[ -f $f ]]; then cat "$f" >&2; fi
    done
}
Xvfb -displayfd 3 -auth /auth -nolisten tcp -screen 0 1280x800x24 -fp built-ins \
    -noreset "${xtest:--extension}" XTEST 3>/tmp/display >&2 & x=$!
trap cleanup EXIT
for ((i=0; i<300; i++)); do
    kill -0 "$x"
    if [[ -s /tmp/display ]] && read -r number </tmp/display; then break; fi
    sleep .1
done
[[ ${number:-} =~ ^[0-9]+$ ]]
export DISPLAY=:$number
niri -c /trial.kdl >/tmp/niri.log 2>&1 & wm=$!
for ((i=0; i<600; i++)); do
    kill -0 "$wm"
    for socket in "$XDG_RUNTIME_DIR"/niri.*.sock; do
        [[ -S $socket ]] || continue
        export NIRI_SOCKET=$socket
        if niri msg outputs >/tmp/outputs && [[ -s /tmp/outputs ]]; then break 2; fi
    done
    sleep .1
done
((i < 600)) || exit 45
[[ $(</tmp/outputs) == *"(winit)"*"Current mode: 1280x800"* ]] || exit 42
if [[ ${1:-} == negative ]]; then
    NIRI_SOCKET=/tmp/run/nonexistent niri msg outputs || exit 43
    exit 44
fi
for s in "$XDG_RUNTIME_DIR"/wayland-*; do
    if [[ -S $s ]]; then export WAYLAND_DISPLAY=${s##*/}; fi
done
# An empty workspace does not exercise a client or the one-window label.
niri msg action focus-workspace one
start_foot() {
    /open-foot "$@" >&2 & client=$!
}
start_bar() {
    GDK_BACKEND=wayland GSETTINGS_BACKEND=memory waybar -c /bar.json -s /bar.css >/tmp/bar.log 2>&1 & bar=$!
}
'''
QUIT = r'''# Quit may close the IPC connection before the acknowledgement.
if ! niri msg action quit --skip-confirmation 2>/tmp/quit; then
    [[ $(</tmp/quit) == *'EOF while parsing a value at line 1 column 0'* ]] || exit 46
fi
wait "$wm"
wm=
[[ $(</tmp/niri.log) == *'quitting as requested'* ]] || exit 47
kill -0 "$x"
'''
TRIAL = START + r'''
delta=0
if [[ ${1:-} == stale ]]; then delta=1; fi
start_foot --hold /usr/bin/bash /terminal "$delta"
for ((i=0; i<300; i++)); do
    kill -0 "$client" "$wm"
    if [[ -s /tmp/term-status ]] && read -r status </tmp/term-status; then
        [[ $status == 0 ]] || exit 58
        window=$(niri msg --json focused-window)
        if [[ $window == *'"app_id":"foot"'* && $window == *'"title":"Foot PTY:'* ]]; then break; fi
    fi
    sleep .1
done
((i < 300)) || exit 51
[[ $window == *'"title":"Foot PTY: 42"'* ]] || exit 52

if [[ ${1:-} == frozen ]]; then export FREEZE=1; fi
start_bar
# Wait for both the actual helper's JSON and a stable painted label.
# The small rectangle excludes the animated glyph to the right of "one".
capture() {
    local line layers hash last= k
    for ((k=0; k<60; k++)); do
        kill -0 "$bar" "$client" "$wm" || exit 51
        if [[ -s /tmp/source ]] && read -r line </tmp/source &&
           [[ $line == *"$1"*'"tooltip": "one: 1 windows"}' ]]; then
            layers=$(niri msg layers) || exit 50
            if [[ $layers == *$'Top layer:\n    Surface:\n      Namespace: "waybar"'* ]]; then
                grim -t ppm -g '0,0 30x40' /tmp/bar.ppm || exit 50
                hash=$(sha256sum /tmp/bar.ppm) || exit 50
                if [[ $hash == "$last" ]]; then
                    snapshot=$hash
                    if [[ $2 == first || ($2 == changed && $hash != "$initial") ||
                          ($2 == back && $hash == "$initial") ]]; then return 0; fi
                fi
                last=$hash
            fi
        fi
        sleep .1
    done
    if [[ $2 == changed && -n $last && $last == "$initial" ]]; then exit 55; fi
    return 1
}
capture '>one</span>' first || exit 53
initial=$snapshot
grim -t png /tmp/desktop.png
niri msg action focus-workspace two
capture '>·</span>' changed || exit 54
niri msg action focus-workspace one
capture '>one</span>' back || exit 56
kill "$bar" "$client"
wait "$bar" || :; wait "$client" || :
bar= client=
''' + QUIT + 'cat /tmp/desktop.png\n'


def public(path):
    p = path.resolve(strict=True)
    st = p.stat()
    if (not p.is_relative_to('/usr') or not p.is_file() or st.st_uid != 0
            or not st.st_mode & 4 or st.st_mode & 0o6022):
        raise ValueError(path)
    return p


def stage_session(root, *, tools=(), libs=(), assets=()):
    agent.stage_bundle(root)
    for d in ('var/lib/xkb', 'dev', 'proc'):
        (root / d).mkdir(parents=True)

    def copy(path):
        src = public(path)
        dst = root / path.relative_to('/')
        dst.parent.mkdir(parents=True, exist_ok=True)
        if not dst.exists():
            shutil.copy(src, dst)

    copy(Path('/usr/share/fonts/liberation/LiberationMono-Regular.ttf'))
    copy(Path('/usr/share/fonts/liberation/LiberationSans-Regular.ttf'))
    copy(Path('/usr/share/glib-2.0/schemas/gschemas.compiled'))
    (root / 'bar.json').write_text(CONFIG)
    (root / 'bar.css').write_text(STYLE)
    (root / 'feed').write_text(FEED)
    (root / 'feed').chmod(0o755)
    for file in Path('/usr/lib/locale/C.utf8').rglob('*'):
        if file.is_file():
            copy(file)
    (root / 'empty').touch()
    (root / 'fonts.conf').write_text('<fontconfig><dir>/usr/share/fonts/liberation</dir>'
                                     '<cachedir>/tmp/cache</cachedir></fontconfig>')
    for asset in ASSETS:
        copy(XKB / asset)
    for asset in assets:
        copy(Path(asset))
    copy(Path('/usr/share/glvnd/egl_vendor.d/50_mesa.json'))
    tools = 'mkdir sleep Xvfb xkbcomp niri foot waybar'.split() + list(tools)
    libs = '''jstack/waybar/niri-workspaces libEGL.so.1 libEGL_mesa.so.0 libGLX_mesa.so.0 libGL.so.1 dri/swrast_dri.so
              libX11.so.6 libX11-xcb.so.1 libXi.so.6 libXcursor.so.1 libXrandr.so.2
              libxkbcommon.so.0 libxkbcommon-x11.so.0 libwayland-server.so.0'''.split() + list(libs)
    for path in ([Path('/usr/bin') / t for t in tools] + [Path('/usr/lib') / l for l in libs]):
        copy(path)
        deps = subprocess.check_output(['ldd', public(path)], env=boot.ENV, text=True, timeout=10)
        for line in deps.splitlines():
            if path.name == "libX11-xcb.so.1" and line.strip() == "statically linked":
                continue
            if line.strip().startswith('linux-vdso.'):
                continue
            m = re.fullmatch(r'\s*(?:\S+ => )?(/\S+) \(0x[0-9a-f]+\)\s*', line)
            if not m:
                raise ValueError(path, line)
            lib = Path(m[1])
            public(lib)
            copy(Path('/usr/lib') / lib.name if lib.parent in (Path('/lib'), Path('/lib64'), Path('/usr/lib64')) else lib)
    (root / 'auth').write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
    (root / 'auth').chmod(0o600)
    (root / 'init').write_text(INIT)
    (root / 'init').chmod(0o755)
    (root / 'open-foot').write_text('#!/usr/bin/bash\n' + FOOT)
    (root / 'open-foot').chmod(0o755)


def stage(root):
    stage_session(root, tools=('grim', 'sha256sum'))
    job = agent.test_machine.FormApplications.TOOL_JOB
    (root / 'tool').write_text(job)
    (root / 'older').write_text(job.replace(' --no-serverless', ''))
    (root / 'trial.kdl').write_text(KDL)
    (root / 'terminal').write_text(TERMINAL)
    (root / 'trial').write_text(TRIAL)


def native(root, *args):
    # Bubblewrap's minimal /dev supplies private devpts for Foot, not a host /dev bind.
    # PID namespace teardown also kills descendants on timeout.
    return subprocess.run(['bwrap', '--unshare-all', '--new-session', '--die-with-parent',
                           '--ro-bind', root, '/', '--proc', '/proc', '--tmpfs', '/tmp',
                           '--tmpfs', '/var/lib/xkb', '--dev', '/dev', '--chdir', '/', '/init', *args],
                          env=boot.ENV, input=b'', capture_output=True, timeout=120)


def guest(image, *args):
    return subprocess.run([boot.KERNEL, '--kvm', '--memory', '3072', '--ticks', '30000',
                           '--wall-ms', '120000', '--initramfs', image, '--', '/init', *args],
                          cwd=image.parent, env=boot.ENV, input=b'', capture_output=True, timeout=135)


class NiriSession(unittest.TestCase):
    screenshot = None

    def test_desktop(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            root.mkdir()
            stage(root)
            image = base / 'niri.cpio'
            boot.archive(root, image)
            self.assertLess(image.stat().st_size, 1 << 30)
            reference = native(root)
            result = guest(image)
            for run in (reference, result):
                self.assertEqual(run.returncode, 0, run.stderr)
                self.assertIn(b'quitting as requested', run.stderr)
                self.assertTrue(run.stdout.startswith(b'\x89PNG\r\n\x1a\n\0\0\0\rIHDR'))
                self.assertEqual(run.stdout[16:24], (1280).to_bytes(4, 'big') + (800).to_bytes(4, 'big'))
                self.assertTrue(run.stdout.endswith(b'IEND\xaeB\x60\x82'))
            self.assertEqual(hashlib.sha256(reference.stdout).hexdigest(),
                             hashlib.sha256(result.stdout).hexdigest())
            for run, directory in ((native, root), (guest, image)):
                for mode, status in (('negative', 43), ('stale', 52), ('frozen', 55)):
                    p = run(directory, mode)
                    self.assertEqual((p.returncode, p.stdout), (status, b''), (run.__name__, mode, p.stderr))
            if self.screenshot is not None:
                with self.screenshot.open('xb') as out:
                    out.write(result.stdout)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, add_help=False)
    parser.add_argument('--screenshot', type=Path)
    options, args = parser.parse_known_args()
    NiriSession.screenshot = options.screenshot
    unittest.main(argv=[sys.argv[0], *args])
