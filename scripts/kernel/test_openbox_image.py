"""Real Openbox desktop with a private Xvfb and an Xlib client."""
import os
from pathlib import Path
import secrets
import subprocess
import tempfile
import unittest

from test_displayapp import ASSETS, XKB
from test_distro_boot import BANNER, ENV, KERNEL, archive, base_tree

CLIENT = r'''
#include <X11/Xatom.h>
#include <X11/Xlib.h>
#include <stdio.h>
#include <unistd.h>
static Display *d;
static Atom atom(const char *name) { return XInternAtom(d, name, False); }

// EWMH scalar or singleton list. Xlib expands format 32 to native long.
static long value(Window w, const char *key, Atom type) {
    Atom actual;
    int format;
    unsigned long count, rest;
    unsigned char *buf = NULL;
    long result = -1;
    if (XGetWindowProperty(d, w, atom(key), 0, 1, False, type, &actual,
                           &format, &count, &rest, &buf) == Success &&
        actual == type && format == 32 && count == 1 && !rest)
        result = *(long *)buf;
    if (buf) XFree(buf);
    return result;
}

static int managed(Window root) {
    const char *key = "_NET_SUPPORTING_WM_CHECK";
    long wm = value(root, key, XA_WINDOW);
    return wm > 0 && value(wm, key, XA_WINDOW) == wm;
}

#define AWAIT(condition, code) do { \
    for (int i = 0; !(condition); ++i) { \
        if (i == 500) return code; \
        usleep(10000); \
    } \
} while (0)

static int switch_to(Window root, const char *desk, int target) {
    XEvent e = {.xclient = {.type = ClientMessage, .window = root,
        .message_type = atom(desk), .format = 32, .data.l = {target, CurrentTime}}};
    return XSendEvent(d, root, False, SubstructureRedirectMask | SubstructureNotifyMask, &e);
}

int main(void) {
    d = XOpenDisplay(NULL);
    if (!d) return 20;
    Window root = DefaultRootWindow(d);
    const char *desk = "_NET_CURRENT_DESKTOP";
    AWAIT(managed(root) && value(root, "_NET_NUMBER_OF_DESKTOPS", XA_CARDINAL) == 2 &&
          value(root, desk, XA_CARDINAL) == 0, 21);
    // Root properties appear before Openbox finishes scanning existing clients.
    // Require a completed round trip through the WM before mapping our window.
    for (int target = 1; target >= 0; --target) {
        if (!switch_to(root, desk, target)) return 23;
        AWAIT(value(root, desk, XA_CARDINAL) == target, 27 + target);
    }
    Window w = XCreateSimpleWindow(d, root, 12, 12, 160, 90, 0, 0, 0x123456);
    XStoreName(d, w, "Form desktop");
    XMapWindow(d, w);
    XWindowAttributes a;
    AWAIT(value(root, "_NET_CLIENT_LIST", XA_WINDOW) == (long)w &&
          value(w, "_NET_WM_DESKTOP", XA_CARDINAL) == 0 &&
          XGetWindowAttributes(d, w, &a) && a.map_state == IsViewable, 22);
    for (int target = 1; target >= 0; --target) {
        if (!switch_to(root, desk, target)) return 23;
        AWAIT(value(root, desk, XA_CARDINAL) == target && XGetWindowAttributes(d, w, &a) &&
              (target ? a.map_state != IsViewable : a.map_state == IsViewable), 24 + target);
        printf("desktop=%ld visible=%d\n", value(root, desk, XA_CARDINAL), a.map_state == IsViewable);
    }
    XDestroyWindow(d, w);
    AWAIT(value(root, "_NET_CLIENT_LIST", XA_WINDOW) == -1 && managed(root), 26);
    XCloseDisplay(d);
    return 0;
}
'''
EXPECTED = b'desktop=1 visible=0\ndesktop=0 visible=1\n'
INIT = r'''#!/bin/sh
set -eu
export PATH=/usr/bin LC_ALL=C HOME=/tmp XAUTHORITY=/auth FONTCONFIG_FILE=/fonts.conf
export XDG_CONFIG_HOME=/tmp/config XDG_CACHE_HOME=/tmp/cache XDG_DATA_HOME=/tmp/data
export XDG_CONFIG_DIRS=/tmp/config XDG_DATA_DIRS=/usr/share XDG_RUNTIME_DIR=/tmp/runtime
export DBUS_SESSION_BUS_ADDRESS=disabled: DBUS_SYSTEM_BUS_ADDRESS=disabled:
export GSETTINGS_BACKEND=memory GIO_USE_VFS=local NO_AT_BRIDGE=1
mkdir -m 700 /tmp/runtime /tmp/config /tmp/cache /tmp/data
mkdir -m 1777 /tmp/.X11-unix
/usr/bin/Xvfb -displayfd 3 -auth /auth -nolisten tcp -screen 0 640x480x24 -fp built-ins \
    -noreset -extension GLX -extension MIT-SHM -extension XTEST 3>/tmp/display >/tmp/xlog 2>&1 &
x=$!
cleanup() {
    set +e
    if [ -n "${wm-}" ]; then kill "$wm"; wait "$wm"; fi
    kill "$x"; wait "$x"
    cat /tmp/xlog /tmp/wlog >&2
}
trap cleanup EXIT
for ((i=0; i<500; i++)); do
    if [ -s /tmp/display ] && read -r n </tmp/display; then break; fi
    sleep 0.01
done
[[ ${n-} =~ ^[0-9]+$ ]] || exit 19
export DISPLAY=:$n
: >/tmp/wlog
if [ "${1-}" != absent ]; then
    /usr/bin/openbox --sm-disable --config-file /rc.xml \
        --startup '/usr/bin/mkdir /tmp/ready' >/tmp/wlog 2>&1 &
    wm=$!
    # Wait for Openbox's own startup hook, not a display property set mid-init.
    for ((i=0; i<500; i++)); do
        [[ -d /tmp/ready ]] && break
        kill -0 "$wm" || exit 30
        sleep 0.01
    done
    [[ -d /tmp/ready ]] || exit 31
fi
/client
kill "$wm"
wait "$wm"
unset wm
kill "$x"
wait "$x"
trap - EXIT
'''


def stage(root):
    base_tree(root, ('bash', 'mkdir', 'sleep', 'cat', 'Xvfb', 'xkbcomp', 'openbox'))
    (root / 'dev').mkdir()
    (root / 'etc').mkdir()
    (root / 'etc/passwd').write_text('root:x:0:0:Root:/tmp:/bin/sh\n'
                                     'form:x:1000:1000:Form:/tmp:/bin/sh\n')
    (root / 'var/lib/xkb').mkdir(parents=True)
    assets = [XKB / name for name in ASSETS] + [Path('/usr/share') / name for name in (
        'themes/Clearlooks/openbox-3/themerc', 'fonts/liberation/LiberationSans-Regular.ttf',
        'X11/locale/locale.alias', 'X11/locale/locale.dir', 'X11/locale/iso8859-1/XLC_LOCALE')]
    for src in assets:
        public = src.resolve(strict=True)
        if not (public.is_relative_to('/usr/share') and public.is_file() and public.stat().st_mode & 4):
            raise ValueError(src)
        dst = root / src.relative_to('/')
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(public.read_bytes())
    (root / 'auth').write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
    (root / 'auth').chmod(0o600)
    (root / 'rc.xml').write_text('''<openbox_config xmlns="http://openbox.org/3.4/rc">
<theme><name>Clearlooks</name></theme>
<desktops><number>2</number><firstdesk>1</firstdesk></desktops>
<menu><file>/menu.xml</file></menu></openbox_config>''')
    (root / 'menu.xml').write_text('<openbox_menu xmlns="http://openbox.org/3.4/menu"/>')
    (root / 'fonts.conf').write_text('<fontconfig><dir>/usr/share/fonts/liberation</dir>'
                                     '<cachedir>/tmp/cache</cachedir></fontconfig>')
    (root / 'init').write_text(INIT)
    (root / 'init').chmod(0o755)
    subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-x', 'c', '-', '-lX11',
                    '-o', 'client'], cwd=root, env=dict(ENV, TMPDIR=str(root / 'tmp')),
                   input=CLIENT.encode(), timeout=30, check=True)


def native(root, *args):
    # Private network (including abstract sockets), PID and mount namespaces.
    return subprocess.run(['bwrap', '--unshare-all', '--uid', '1000', '--gid', '1000',
                           '--die-with-parent', '--new-session',
                           '--ro-bind', root, '/', '--dev', '/dev', '--tmpfs', '/tmp',
                           '--tmpfs', '/var/lib/xkb', '--chdir', '/', '/init', *args],
                          env=ENV, input=b'', capture_output=True, timeout=30)


class OpenboxImage(unittest.TestCase):
    def test_desktop(self):
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
            base = Path(tmp).resolve()
            root = base / 'root'
            root.mkdir()
            stage(root)
            ref = native(root)
            self.assertEqual((ref.returncode, ref.stdout, ref.stderr), (0, EXPECTED, b''))
            missing = native(root, 'absent')
            self.assertEqual((missing.returncode, missing.stdout), (21, b''), missing.stderr)
            image = base / 'desktop.cpio'
            archive(root, image)
            result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '1024',
                                     '--initramfs', image, '--', '/init'], cwd=base, env=ENV,
                                    input=b'', capture_output=True, timeout=600)
            self.assertEqual((result.returncode, result.stdout, result.stderr),
                             (0, BANNER + ref.stdout + b'\nForm Kernel: exit 0x0 \n', b''))


if __name__ == '__main__':
    unittest.main()
