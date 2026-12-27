"""Desktop process fixtures, strictly for anonymous newc archives in the two guests."""
from pathlib import Path

if __package__:
    from . import arch_userspace as arch
    from .guest_build import run
else:
    import arch_userspace as arch
    from guest_build import run

HERE = Path(__file__).resolve().parent
WAYLAND = b'WAYLAND registry compositor shm memfd scm_rights pixman 64x32 pixels=2048 release frame=1234 ok'
X11 = b'X11 display=:17 depth=24 TrueColor 32x24 base=547 inset=221 verified=768'


def _client(work, name, flags, *extra):
    guest = work / (name + '.elf')
    run(work, 'clang', '-std=gnu11', '-O2', '-Wall', '-Wextra', '-Werror', '-fno-pie', '-no-pie',
        HERE / ('desktop_' + name + '.c'), *flags, '-o', guest)
    guest.chmod(0o600)
    deps = arch._dependencies(run(work, 'readelf', '-Wld', guest).decode('ascii'))
    files = arch._files(('/bin/sh', '/usr/bin/sleep', *extra, *deps))
    files['/desktop'] = guest.read_bytes()
    return files


# Neither guest has a host Wayland display, inherited file descriptors or a
# compositor socket. All pixel transport and synchronization happen inside it.
_WL_INIT = br'''#!/bin/sh
/desktop
printf 'DESKTOP status=%d\n' "$?"
printf 'FORM CONTROL DONE\n'
/usr/bin/sleep 1
'''


def wayland(work):
    files = _client(work, 'wayland', ('-I/usr/include/pixman-1', '-lwayland-server',
                                       '-lwayland-client', '-lpixman-1'))
    return {'/init': _WL_INIT, '/tmp': None, **files}


# Copy known public definition files only, not the user's keymap, display
# configuration, font cache, account data, Xauthority or socket directory.
_KEYBOARD = '''rules/evdev rules/base keycodes/evdev keycodes/aliases
    types/complete types/basic types/pc types/mousekeys types/iso9995 types/level5 types/extra types/numpad
    compat/complete compat/basic compat/iso9995 compat/mousekeys compat/accessx
    compat/misc compat/xfree86 compat/level5 compat/caps compat/ledcaps
    compat/lednum compat/ledscroll compat/xtest symbols/us symbols/pc
    symbols/srvr_ctrl symbols/altwin symbols/keypad symbols/inet symbols/nbsp
    symbols/level3 symbols/latin symbols/compose symbols/group geometry/pc'''.split()


def _keyboard():
    base = Path('/usr/share/xkeyboard-config-2')
    owned = set(arch._run('/usr/bin/pacman', '-Qlq', 'xkeyboard-config').splitlines())
    files = {}
    for suffix in _KEYBOARD:
        path = base / suffix
        if (str(path) not in owned or path.resolve(strict=True) != path or not path.is_file() or
                not 0 < path.stat().st_size <= (1 << 20)):
            raise ValueError('unexpected keyboard definition')
        for component in (path, *path.parents):
            info = component.lstat()
            if info.st_uid or info.st_mode & 0o022:
                raise ValueError('untrusted keyboard definition')
        files['/usr/share/X11/xkb/' + suffix] = path.read_bytes()
    return files


_X_INIT = br'''#!/bin/sh
export HOME=/root PATH=/usr/bin:/bin LC_ALL=C
/usr/bin/Xvfb :17 -nolisten tcp -screen 0 320x200x24 -xkbdir /usr/share/X11/xkb -extension GLX -terminate -displayfd 3 3>&1 | (
    read -r number && [ "$number" = 17 ] && /desktop
)
printf 'DESKTOP status=%d\n' "$?"
printf 'FORM CONTROL DONE\n'
/usr/bin/sleep 1
'''


def x11(work):
    files = _client(work, 'xcb', ('-lxcb',), '/usr/bin/Xvfb', '/usr/bin/xkbcomp')
    return {'/init': _X_INIT, '/root': None, '/tmp': None,
            '/var/lib/xkb': None, **files, **_keyboard()}
