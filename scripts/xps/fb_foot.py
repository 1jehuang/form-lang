"""Build the untrusted, guest-only Wayland session for the Form RAM console."""
from pathlib import Path
import stat
import tempfile

if __package__:
    from . import arch_userspace as arch, desktop
    from .guest_build import run
else:
    import arch_userspace as arch, desktop
    from guest_build import run


BACKGROUND = bytes.fromhex('111c2a')
_FONT = '/usr/share/fonts/liberation/LiberationMono-Regular.ttf'
_TERM = '/usr/share/terminfo/f/foot'
_SHELL = '/usr/share/wayland-protocols/stable/xdg-shell/xdg-shell.xml'
_LOCALE = '/usr/lib/locale/C.utf8/LC_CTYPE'
# desk passes the validated mode's Liberation Mono pixel size with foot -f.
_CONFIG = f'''[main]
pad=12x10
workers=1
resize-by-cells=no
[colors-dark]
background={BACKGROUND.hex()}
foreground=e8edf5
[csd]
preferred=none
[tweak]
max-shm-pool-size-mb=0
'''.encode('ascii')


def _asset(name, package):
    """Only named public Arch package assets, never user config or caches."""
    path = Path(name)
    for part in path.parents:
        info = part.lstat()
        if not stat.S_ISDIR(info.st_mode) or info.st_uid or info.st_mode & 0o022:
            raise ValueError('untrusted public asset directory')
    info = path.lstat()
    if (not stat.S_ISREG(info.st_mode) or info.st_uid or info.st_mode & 0o022 or
            not info.st_mode & 4 or not 0 < info.st_size <= 1 << 20 or
            arch._run('/usr/bin/pacman', '-Qqo', name) != package + '\n'):
        raise ValueError('unexpected public asset')
    with path.open('rb') as f:
        data = f.read((1 << 20) + 1)
    if len(data) != info.st_size:
        raise ValueError('public asset changed')
    return data


def _keymap(work):
    # Compile one self-contained XKB v1 map. The only include directory is a
    # private copy of the same validated package definitions as desktop.py.
    base = work / 'definitions'
    for name, data in desktop._keyboard().items():
        path = base / Path(name).relative_to('/usr/share/X11/xkb')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    data = run(work, 'xkbcli', 'compile-keymap', '--include', base, '--format', '1',
               '--rules', 'evdev', '--model', 'pc105', '--layout', 'us')
    if not data.startswith(b'xkb_keymap {') or b'\0' in data or len(data) >= 1 << 20:
        raise ValueError('unexpected US keymap')
    return data + b'\0'  # wl_keyboard.keymap includes the final NUL in its size


def files(work: Path) -> dict[str, bytes]:
    """Return newc additions to the Arch Bash console. Never run desk on the host."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp).resolve()
        (d / 'shell.xml').write_bytes(_asset(_SHELL, 'wayland-protocols'))
        for mode, name in (('server-header', 'xdg.h'), ('private-code', 'xdg.c')):
            run(d, 'wayland-scanner', mode, 'shell.xml', name)
        exe = d / 'desk'
        run(d, 'clang', '-std=gnu11', '-O2', '-Wall', '-Wextra', '-Werror',
            '-Wno-unused-parameter', '-I.', Path(__file__).resolve().with_suffix('.c'),
            'xdg.c', '-lwayland-server', '-lxkbcommon', '-o', exe)
        exe.chmod(0o600)
        deps = arch._dependencies(run(d, 'readelf', '-Wld', exe).decode('ascii'))
        return {**arch._files(('/usr/bin/foot', *deps)), '/usr/bin/desk': exe.read_bytes(),
                _TERM: _asset(_TERM, 'ncurses'), _FONT: _asset(_FONT, 'ttf-liberation'),
                _LOCALE: _asset(_LOCALE, 'glibc'), '/etc/desk/keymap': _keymap(d),
                '/etc/desk/empty': b'\n', '/etc/desk/foot.ini': _CONFIG,
                '/etc/desk/fonts.conf': (b'<fontconfig><dir>/usr/share/fonts/liberation</dir>'
                                         b'<cachedir>/tmp/fonts</cachedir></fontconfig>')}
