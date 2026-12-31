"""Untrusted, offline Niri-on-Xvfb additions to the Arch RAM console.

No guest binary is run while collecting files. Like arch_userspace, assume a
stable, trusted Arch package tree and local package database during the build.
"""
from pathlib import Path
import re
import tempfile

if __package__:
    from . import arch_userspace as arch, desktop, fb_foot, gtk_locale
    from .guest_build import run
else:
    import arch_userspace as arch, desktop, fb_foot, gtk_locale
    from guest_build import run


# winit, EGL and XKB load some of these at runtime, outside DT_NEEDED. The
# existing console and desk supply Bash, Foot, fonts, terminfo and C.UTF-8.
_ROOTS = {
    '/usr/bin/niri': 'niri', '/usr/bin/Xvfb': 'xorg-server-xvfb',
    '/usr/bin/xkbcomp': 'xorg-xkbcomp', '/usr/bin/env': 'coreutils',
    '/usr/lib/libEGL.so.1': 'libglvnd', '/usr/lib/libEGL_mesa.so.0': 'mesa',
    '/usr/lib/libX11.so.6': 'libx11', '/usr/lib/libX11-xcb.so.1': 'libx11',
    '/usr/lib/libXdamage.so.1': 'libxdamage', '/usr/lib/libXtst.so.6': 'libxtst',
    '/usr/lib/libXi.so.6': 'libxi', '/usr/lib/libXcursor.so.1': 'libxcursor',
    '/usr/lib/libXrandr.so.2': 'libxrandr', '/usr/lib/libxkbcommon.so.0': 'libxkbcommon',
    '/usr/lib/libxkbcommon-x11.so.0': 'libxkbcommon-x11',
    '/usr/lib/libwayland-server.so.0': 'wayland',
}
_MESA = '/usr/share/glvnd/egl_vendor.d/50_mesa.json'
_ICU = '/usr/lib/libicudata.so.78'
# libLLVM alone exceeds 160 MiB. Bound the *input* including unreduced ICU,
# without raising the generic Arch collector's limits for any other guest.
_MAX_ELFS = 192
_MAX_BYTES = 384 << 20


# A nested desk would consume the same keyboard as its parent. No inherited
# X server or user startup scripts enter the session.
_LAUNCH = br'''#!/usr/bin/bash
if [[ -v FORM_DESK || ! -t 0 || ! -t 1 ]]; then
    echo 'niri-desk: start from the text console' >&2
    exit 1
fi
exec /usr/bin/env -i PATH=/usr/bin:/bin HOME=/tmp TMPDIR=/tmp FORM_DESK=1 \
    LANG=C SHELL=/usr/bin/bash EDITOR=nano HISTFILE=/dev/null INPUTRC=/dev/null \
    FONTCONFIG_FILE=/etc/desk/fonts.conf XCOMPOSEFILE=/etc/desk/empty \
    LIBGL_ALWAYS_SOFTWARE=1 GALLIUM_DRIVER=softpipe WINIT_UNIX_BACKEND=x11 \
    /usr/bin/bash /etc/niri/session
'''

_KDL = b'''animations { off; }
xwayland-satellite { off; }
hotkey-overlay { skip-at-startup; }
layout {
    gaps 16
    default-column-width { proportion 1.0; }
    focus-ring {
        width 4
        active-color "#62b6df"
    }
}
binds {
    Alt+Return { spawn "/usr/bin/bash" "/etc/niri/terminal"; }
    Alt+Left { focus-column-left; }
    Alt+Right { focus-column-right; }
    Alt+R { switch-preset-column-width; }
    Alt+F { maximize-column; }
    Alt+Space { toggle-overview; }
    Alt+Q { close-window; }
}
'''

# Use one launcher for the first terminal and compositor-created terminals.
_TERMINAL = br'''cd /tmp || exit 1
export LC_CTYPE=C.UTF-8
exec foot -c /etc/desk/foot.ini -f 'Liberation Mono:pixelsize=20' \
    /usr/bin/bash --noprofile --rcfile /etc/niri/bash.rc -i
'''

_BASH = br'''[[ $- == *i* && -t 0 && -t 1 ]] || exit 1
PS1='niri> '
printf '\033]2;Form Niri\007Alt+Enter: terminal   Alt+Left/Right: focus   Alt+R: resize   F12: console\n'
'''

_SESSION = br'''set -eu
umask 077
dir=/tmp/form-niri
mkdir "$dir"
cleanup() {
    set +e
    trap '' INT HUP TERM
    for child in ${foot:-} ${wm:-} ${x:-}; do
        kill "$child" 2>/dev/null
        wait "$child" 2>/dev/null
    done
    rm -rf -- "$dir" || exit 1
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
# No output to the active VT while the bridge owns the display. Preserve
# stdin for its tty setup. All sockets and the cookie live only in this VM.
exec >/dev/null 2>&1
export XDG_RUNTIME_DIR=$dir/run XDG_CONFIG_HOME=$dir/config XDG_CACHE_HOME=$dir/cache
export XDG_DATA_HOME=$dir/data XDG_STATE_HOME=$dir/state XAUTHORITY=$dir/auth
mkdir "$XDG_RUNTIME_DIR" "$XDG_CONFIG_HOME" "$XDG_CACHE_HOME" "$XDG_DATA_HOME" "$XDG_STATE_HOME"
mkdir -m 1777 -p /tmp/.X11-unix
# FamilyWild, empty address/display (assigned by -displayfd), 18-byte
# mechanism name and 16 bytes from the guest, never a host Xauthority.
printf '\377\377\0\0\0\0\0\022MIT-MAGIC-COOKIE-1\0\020' >"$XAUTHORITY"
head -c 16 /dev/urandom >>"$XAUTHORITY"
[[ $(wc -c <"$XAUTHORITY") == 44 ]]
Xvfb -displayfd 3 -auth "$XAUTHORITY" -nolisten tcp -screen 0 1280x800x24 -fp built-ins \
    -noreset -extension GLX +extension XTEST +extension DAMAGE 3>"$dir/display" & x=$!
for ((i=0; i<300; i++)); do
    kill -0 "$x"
    if [[ -s $dir/display ]] && read -r number <"$dir/display"; then break; fi
    sleep .1
done
[[ ${number:-} =~ ^[0-9]+$ ]]
export DISPLAY=:$number
niri -c /etc/niri/config.kdl & wm=$!
for ((i=0; i<300; i++)); do
    kill -0 "$wm" "$x"
    for socket in "$XDG_RUNTIME_DIR"/niri.*.sock; do
        [[ -S $socket ]] || continue
        export NIRI_SOCKET=$socket
        if modes=$(niri msg outputs) && [[ $modes == *'(winit)'*'Current mode: 1280x800'* ]]; then
            break 2
        fi
    done
    sleep .1
done
((i < 300))
for socket in "$XDG_RUNTIME_DIR"/wayland-*; do
    if [[ -S $socket ]]; then export WAYLAND_DISPLAY=${socket##*/}; fi
done
[[ -n ${WAYLAND_DISPLAY:-} ]]
/usr/bin/bash /etc/niri/terminal & foot=$!
# Wait for the interactive shell's OSC title, not just a listening socket.
for ((i=0; i<300; i++)); do
    kill -0 "$foot" "$wm" "$x"
    window=$(niri msg --json focused-window)
    if [[ $window == *'"app_id":"foot"'* && $window == *'"title":"Form Niri"'* ]]; then break; fi
    sleep .1
done
((i < 300))
/usr/lib/form/niri-fb 2>"$dir/bridge"
[[ $(<"$dir/bridge") == 'niri-fb: ready' ]]
'''


def _libraries(work, bridge):
    metadata = run(work, 'readelf', '-Wld', bridge).decode('ascii')
    pending = dict.fromkeys((*_ROOTS, *arch._dependencies(metadata)))
    result = {}
    remaining = _MAX_BYTES
    while pending:
        if len(result) + len(pending) > _MAX_ELFS:
            raise ValueError('too many Niri dependencies')
        guest, _ = pending.popitem()
        path = arch._host(guest)
        info = path.stat()
        if info.st_mode & 0o6000 or not 64 <= info.st_size <= remaining:
            raise ValueError('unexpected Niri package input')
        package = arch._run('/usr/bin/pacman', '-Qqo', str(path))
        if (not re.fullmatch(r'[A-Za-z0-9_+@.-]+\n', package) or
                guest in _ROOTS and package != _ROOTS[guest] + '\n'):
            raise ValueError('unexpected owner of ' + guest)
        with path.open('rb') as source:
            data = source.read(info.st_size + 1)
        if (len(data) != info.st_size or not data.startswith(b'\x7fELF\x02\x01') or
                data[18:20] != b'\x3e\0'):  # EM_X86_64
            raise ValueError('unexpected ELF for ' + guest)
        remaining -= len(data)
        if guest == _ICU:
            if package != 'icu\n':
                raise ValueError('unexpected ICU package owner')
            data = gtk_locale.english(work, data)
        result[guest] = data
        metadata = arch._run('/usr/bin/readelf', '-Wld', str(path))
        for dep in arch._dependencies(metadata, owner=guest):
            if dep not in result:
                pending[dep] = None
    if _ICU not in result:
        raise ValueError('expected pinned ICU 78 for Niri')
    return result


def files(work: Path) -> dict[str, bytes | None]:
    """Merge with arch_console and fb_foot additions, checking shared bytes."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        bridge = d / 'niri-fb'
        run(d, 'cc', '-std=gnu11', '-O2', '-Wall', '-Wextra', '-Werror',
            Path(__file__).resolve().with_suffix('.c'), '-lX11', '-lXdamage', '-lXtst', '-o', bridge)
        bridge.chmod(0o600)
        additions = {**_libraries(d, bridge), **desktop._keyboard(),
                     _MESA: fb_foot._asset(_MESA, 'mesa'), '/var/lib/xkb': None,
                     '/usr/lib/form/niri-fb': bridge.read_bytes(), '/usr/bin/niri-desk': _LAUNCH,
                     '/etc/niri/session': _SESSION, '/etc/niri/config.kdl': _KDL,
                     '/etc/niri/terminal': _TERMINAL, '/etc/niri/bash.rc': _BASH}
        if sum(len(data) for data in additions.values() if data is not None) > _MAX_BYTES:
            raise ValueError('Niri additions exceed budget')
        return additions
