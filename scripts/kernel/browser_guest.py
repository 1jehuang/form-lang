"""Stage the native Form browser and the separate Qt reference viewer."""
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile

from test_displayapp import ASSETS, XKB
from test_distro_boot import ENV, KERNEL, base_tree, copy_public

HOME = '''<!doctype html><html><head><title>Desktop</title></head>
<body style="background-color:#f5f3ee;color:#183756;">
<table width="100%" cellspacing="0" cellpadding="22">
<tr><td style="background-color:#183756;color:white">
<p style="font-size:13px;letter-spacing:2px">FORM OS &nbsp; / &nbsp; OFFLINE HELP</p>
<p style="font-size:32px"><b>Desktop shortcuts</b></p></td></tr>
<tr><td><p style="font-size:20px"><b>Get around Niri</b></p>
<table width="100%" cellspacing="0" cellpadding="5">
<tr><td width="35%"><b>Alt+Enter</b></td><td>Open a Foot terminal</td></tr>
<tr><td><b>Alt+1 or Alt+2</b></td><td>Switch workspaces</td></tr>
<tr><td><b>Alt+Left or Alt+Right</b></td><td>Focus the column on that side</td></tr>
<tr><td><b>Alt+B</b></td><td>Open this help viewer</td></tr>
<tr><td><b>Alt+Q</b></td><td>Close the focused guest window</td></tr>
</table>
<p>To finish the session successfully, type <b>exit 0</b> in the first shell.</p>
<p style="font-size:20px"><b>Try the installed tools</b></p>
<p><a href="notes/tools.html" style="color:#00645e"><b>Tools &amp; limits</b></a>
&nbsp; Edit a file, check a Form component and learn what persists.</p>
<p style="font-size:14px;color:#46617c">Tab selects a link. Enter opens it.
Ctrl+[ goes back and Ctrl+] goes forward.</p></td></tr>
</table></body></html>'''
TOOLS = '''<!doctype html><html><head><title>Tools</title></head>
<body style="background-color:#f5f3ee;color:#183756;">
<table width="100%" cellspacing="0" cellpadding="22">
<tr><td style="background-color:#00645e;color:white">
<p style="font-size:13px;letter-spacing:2px">FORM OS &nbsp; / &nbsp; OFFLINE HELP</p>
<p style="font-size:32px"><b>Tools &amp; limits</b></p></td></tr>
<tr><td><p style="font-size:20px"><b>In a terminal</b></p>
<p>Press <b>Alt+Enter</b>, then try these commands one at a time.</p>
<table width="100%" cellspacing="0" cellpadding="6">
<tr><td bgcolor="#e0ede9"><tt>nano hello.txt</tt></td><td>Ctrl+O, Enter saves. Ctrl+X exits.</td></tr>
<tr><td bgcolor="#e0ede9"><tt>form --version</tt></td><td>Show the installed Form version.</td></tr>
<tr><td bgcolor="#e0ede9"><tt>form --check --kind rows /double.form</tt></td><td>Check two affine proofs.</td></tr>
</table>
<p style="font-size:20px"><b>Before you exit</b></p>
<p>Home is temporary. With a volume, write files under <b>/persist</b> and
type <b>save</b> to checkpoint them. Type <b>exit 0</b> in the first shell
to save and quit.</p>
<p>This guest uses a software display and a US keyboard. There is no outside
network. Use sample data only, never credentials or personal files.</p>
<p><a href="../index.html" style="color:#00645e"><b>Desktop shortcuts</b></a></p></td></tr>
</table></body></html>'''
INIT = r'''#!/bin/sh
set -eu
umask 077
export PATH=/usr/bin LC_ALL=C.UTF-8 HOME=/tmp/home XAUTHORITY=/auth FONTCONFIG_FILE=/fonts.conf
export XDG_RUNTIME_DIR=/tmp/runtime XDG_CACHE_HOME=/tmp/cache XDG_CONFIG_HOME=/tmp/config
export QT_QPA_PLATFORM=xcb QT_STYLE_OVERRIDE=Fusion
mkdir -m 700 "$HOME" "$XDG_RUNTIME_DIR" "$XDG_CACHE_HOME" "$XDG_CONFIG_HOME"
case "${1-}" in
    wrong-link|stale-color) cd "/$1" ;;
    '') cd /usr/share/form-help ;;
    *) exit 19 ;;
esac
mkdir -m 1777 /tmp/.X11-unix
Xvfb -displayfd 3 -auth /auth -nolisten tcp -screen 0 640x640x24 -fp built-ins \
    -noreset -extension GLX -extension MIT-SHM -extension XTEST 3>/tmp/display >/tmp/xlog 2>&1 &
x=$!
cleanup() {
    kill "$x" && wait "$x"
}
trap cleanup EXIT
for ((i=0; i<300; i++)); do
    kill -0 "$x" || { cat /tmp/xlog >&2; exit 20; }
    if [[ -s /tmp/display ]] && read -r n </tmp/display; then break; fi
    sleep .05
done
[[ ${n-} =~ ^[0-9]+$ ]] || exit 21
export DISPLAY=:$n
/browser
trap - EXIT
cleanup
'''


def stage_public(root, path):
    src = path.resolve(strict=True)
    st = src.stat()
    if (not src.is_relative_to('/usr') or not src.is_file() or st.st_uid
            or not st.st_mode & 4 or st.st_mode & 0o6022):
        raise ValueError(path)
    dst = root / path.relative_to('/')
    dst.parent.mkdir(parents=True, exist_ok=True)
    if not dst.exists():
        shutil.copy(src, dst)
    return src


def pages(directory, home=HOME, tools=TOOLS):
    (directory / 'notes').mkdir(parents=True)
    (directory / 'index.html').write_text(home)
    (directory / 'notes/tools.html').write_text(tools)


def stage_client(root, source, output, modules, plugins):
    # Only the locally compiled client and fixed system plugins go to ldd.
    flags = shlex.split(subprocess.check_output(
        ['pkg-config', '--cflags', '--libs', 'Qt6Widgets', *modules],
        cwd=root, env=ENV, text=True, timeout=10))
    client = Path(__file__).resolve().with_name(source)
    subprocess.run(['c++', '-O2', '-fPIC', '-Wall', '-Wextra', '-Werror', client, '-o', output, *flags],
                   cwd=root, env=dict(ENV, TMPDIR=str(root / 'tmp')), timeout=45, check=True)
    binaries = [root / output]
    for name in plugins:
        binaries.append(stage_public(root, Path('/usr/lib/qt6/plugins') / name))
    stage_libraries(root, binaries)
    for name in ('LiberationSans-Regular.ttf', 'LiberationSans-Bold.ttf', 'LiberationMono-Regular.ttf'):
        stage_public(root, Path('/usr/share/fonts/liberation') / name)
    pages(root / 'usr/share/form-help')


def stage_libraries(root, binaries):
    """Only inspect locally built clients and fixed public system libraries."""
    for binary in binaries:
        deps = subprocess.check_output(['ldd', binary], env=ENV, text=True, timeout=10)
        for line in deps.splitlines():
            if line.strip().startswith('linux-vdso.'):
                continue
            match = re.fullmatch(r'\s*(?:\S+ => )?(/\S+) \(0x[0-9a-f]+\)\s*', line)
            if not match:
                raise ValueError(binary, line)
            path = Path(os.path.normpath(match[1]))
            target = root / 'usr/lib' / path.name
            if not target.exists():
                copy_public(path, target)


def stage_native(root, binary, *, niri=False):
    exe = root / 'usr/bin/form-browser'
    shutil.copyfile(binary, exe)
    exe.chmod(0o755)
    # Arch's SDL2 compatibility layer loads SDL3 at runtime.
    sdl3 = Path('/usr/lib/libSDL3.so.0')
    plugins = [sdl3] if sdl3.is_file() else []
    if niri:
        plugins.extend(Path('/usr/lib') / name for name in (
            'libwayland-client.so.0', 'libwayland-cursor.so.0',
            'libwayland-egl.so.1', 'libxkbcommon.so.0'))
        shutil.copytree(binary.parent / 'pages', root / 'usr/share/form-browser')
    stage_libraries(root, [exe, *(stage_public(root, path) for path in plugins)])
    for family in ('Sans', 'Mono'):
        for style in ('Regular', 'Bold', 'Italic', 'BoldItalic'):
            stage_public(root, Path(f'/usr/share/fonts/liberation/Liberation{family}-{style}.ttf'))
    if not (root / 'usr/share/form-help/index.html').exists():
        pages(root / 'usr/share/form-help')


def stage_browser(root):
    """Keep the Qt reference on Alt+B. Alt+W uses the new native client."""
    stage_client(root, 'browser_guest_wayland.cpp', 'usr/bin/form-help', (),
                 ('platforms/libqwayland.so', 'wayland-shell-integration/libxdg-shell.so'))
    build = Path(__file__).resolve().parents[2] / 'browser/build.py'
    with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
        # A cold build also proves the mapped instructions, rfPublish
        # lowering and document transactions before staging any bytes.
        subprocess.run([sys.executable, '-IB', build, '--output', tmp], cwd=root,
                       env=ENV, timeout=300, check=True, stdout=subprocess.DEVNULL)
        stage_native(root, Path(tmp) / 'form-browser', niri=True)


def stage(root):
    base_tree(root, ('bash', 'mkdir', 'sleep', 'cat', 'Xvfb', 'xkbcomp'))
    (root / 'dev').mkdir()
    (root / 'var/lib/xkb').mkdir(parents=True)
    for asset in ASSETS:
        stage_public(root, XKB / asset)
    for path in Path('/usr/lib/locale/C.utf8').rglob('*'):
        if path.is_file():
            stage_public(root, path)
    (root / 'fonts.conf').write_text('<fontconfig><dir>/usr/share/fonts/liberation</dir>'
                                     '<cachedir>/tmp/cache</cachedir></fontconfig>')
    (root / 'auth').write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
    (root / 'auth').chmod(0o600)
    stage_client(root, 'browser_guest.cpp', 'browser', ('Qt6Test',), ('platforms/libqxcb.so',))
    pages(root / 'wrong-link', home=HOME.replace('notes/tools.html', 'notes/other.html'))
    (root / 'wrong-link/notes/other.html').write_text(TOOLS)
    pages(root / 'stale-color', tools=TOOLS.replace('#00645e', '#183756', 1))
    (root / 'init').write_text(INIT)
    (root / 'init').chmod(0o755)


def guest(image, *args):
    return subprocess.run([KERNEL, '--kvm', '--memory', '1024', '--wall-ms', '45000',
                           '--initramfs', image, '--', '/init', *args],
                          cwd=image.parent, env=ENV, input=b'', capture_output=True, timeout=55)
