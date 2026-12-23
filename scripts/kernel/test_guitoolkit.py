"""Guest-only Xvfb. Native control is a software raster, not a host X server."""
from pathlib import Path
import os
import shlex
import secrets
import subprocess
import tempfile
import unittest

KERNEL = Path(__file__).resolve().parents[2] / '.lake/serverless/form-kernel'
XKB = Path('/usr/share/X11/xkb')
ASSETS = '''
rules/base rules/evdev keycodes/evdev keycodes/xfree86 keycodes/aliases geometry/pc
symbols/pc symbols/us symbols/inet symbols/srvr_ctrl symbols/keypad symbols/kpdl
types/complete types/basic types/pc types/iso9995 types/extra types/level5
types/numpad types/mousekeys compat/complete compat/basic compat/iso9995
compat/mousekeys compat/accessx compat/misc compat/xfree86 compat/level5
compat/caps compat/ledcaps compat/lednum compat/ledscroll
'''.split()
ENV = {'PATH': '/usr/bin:/bin', 'DISPLAY': '', 'LC_ALL': 'C'}
GUEST_ENV = """
PATH=/usr/bin:/bin LC_ALL=C HOME=/tmp XAUTHORITY=/display.auth GDK_BACKEND=x11
GDK_SCALE=1 GDK_GL=disable GTK_THEME=Adwaita GTK_IM_MODULE=gtk-im-context-simple
NO_AT_BRIDGE=1 GTK_USE_PORTAL=0 GSETTINGS_BACKEND=memory GIO_USE_VFS=local
DBUS_SESSION_BUS_ADDRESS=disabled: DBUS_SYSTEM_BUS_ADDRESS=disabled:
FONTCONFIG_FILE=/fonts.conf
""".split()
METADATA = ['/usr/share/glib-2.0/schemas/gschemas.compiled',
            '/usr/share/X11/locale/locale.alias', '/usr/share/X11/locale/locale.dir',
            '/usr/share/X11/locale/iso8859-1/XLC_LOCALE']
CPU = ['taskset', '-c', str(min(os.sched_getaffinity(0)))]
EXPECTED = (b'......\n..###.\n..###.\n......\n')
SOURCE = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <cairo.h>

static int report(const uint32_t *pixels) {
    char out[28];
    for (int y=0; y<4; y++) {
        for (int x=0; x<6; x++) {
            uint32_t rgb = pixels[y*6+x] & 0xffffff;
            if (rgb != 0x123456 && rgb != 0xabcdef) return 11;
            out[y*7+x] = rgb == 0x123456 ? '.' : '#';
        }
        out[y*7+6] = '\n';
    }
    return fwrite(out, 1, sizeof out, stdout) == sizeof out ? 0 : 12;
}
static void paint(cairo_t *cr) {
    cairo_set_source_rgb(cr, 18/255., 52/255., 86/255.);
    cairo_paint(cr);
    cairo_set_source_rgb(cr, 171/255., 205/255., 239/255.);
    cairo_rectangle(cr, 2, 1, 3, 2);
    cairo_fill(cr);
}
#ifndef GUEST
int main(int argc, char **argv) {
    (void)argv;
    uint32_t raster[24];
    cairo_surface_t *surface = cairo_image_surface_create_for_data(
        (unsigned char *)raster, CAIRO_FORMAT_RGB24, 6, 4, 24);
    cairo_t *cr = cairo_create(surface);
    paint(cr);
    cairo_surface_flush(surface);
    if (cairo_status(cr) || cairo_surface_status(surface)) return 10;
    cairo_destroy(cr);
    cairo_surface_destroy(surface);
    if (argc > 1) raster[8] ^= 1;
    return report(raster);
}
#else
#include <gtk/gtk.h>
#include <gdk/gdkx.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

static int result = 20;
static gboolean scheduled;

// Read the actual X window after GTK has committed the frame.
static gboolean inspect(gpointer area) {
    GdkWindow *win = gtk_widget_get_window(area);
    GdkPixbuf *pix = gdk_pixbuf_get_from_window(win, 0, 0, 6, 4);
    if (pix && gdk_pixbuf_get_bits_per_sample(pix) == 8 &&
        gdk_pixbuf_get_width(pix) == 6 && gdk_pixbuf_get_height(pix) == 4) {
        uint32_t rgb[24];
        for (int y=0; y<4; y++) for (int x=0; x<6; x++) {
            const guchar *p = gdk_pixbuf_get_pixels(pix) + y*gdk_pixbuf_get_rowstride(pix)
                              + x*gdk_pixbuf_get_n_channels(pix);
            rgb[y*6+x] = (p[0]<<16) | (p[1]<<8) | p[2];
        }
        result = report(rgb);
    }
    if (pix) g_object_unref(pix);
    gtk_main_quit();
    return G_SOURCE_REMOVE;
}

static gboolean draw(GtkWidget *area, cairo_t *cr, gpointer unused) {
    (void)unused;
    paint(cr);
    if (!scheduled && gtk_widget_get_mapped(area) && gtk_main_level() && !cairo_status(cr)) {
        scheduled = TRUE;
        g_idle_add(inspect, area);
    }
    return TRUE;
}

static int app(unsigned number) {
    char display[24];
    snprintf(display, sizeof display, ":%u", number);
    if (setenv("DISPLAY", display, 1) || !gtk_init_check(NULL, NULL)) return 21;
    if (!GDK_IS_X11_DISPLAY(gdk_display_get_default())) return 22;
    GtkWidget *window = gtk_window_new(GTK_WINDOW_TOPLEVEL);
    gtk_window_set_decorated(GTK_WINDOW(window), FALSE);
    GtkWidget *area = gtk_drawing_area_new();
    gtk_widget_set_size_request(area, 32, 24);
    gtk_container_add(GTK_CONTAINER(window), area);
    g_signal_connect(area, "draw", G_CALLBACK(draw), NULL);
    gtk_widget_show_all(window);
    gtk_main();
    gtk_widget_destroy(window);
    return result;
}

static int client(int ready) {
    unsigned number = 0, n = 0;
    char ch;
    do {
        if (read(ready, &ch, 1) != 1) return 30;
        if (ch == '\n') break;
        if (++n > 5 || ch < '0' || ch > '9') return 31;
        number = number*10 + ch-'0';
    } while (1);
    if (!n) return 32;
    pid_t child = fork();
    if (child < 0) return 33;
    if (!child) exit(app(number));
    int status;
    if (waitpid(child, &status, 0) != child || !WIFEXITED(status)) return 34;
    return WEXITSTATUS(status);
}

int main(void) {
    const char *dirs[] = {"/var", "/var/lib", "/var/lib/xkb", "/tmp", "/tmp/.X11-unix"};
    for (unsigned i=0; i<sizeof dirs/sizeof *dirs; i++)
        if (mkdir(dirs[i], 01777) && errno != EEXIST) return 41;
    int p[2];
    if (pipe(p)) return 42;
    pid_t pid = fork();
    if (pid < 0) return 43;
    if (!pid) {
        close(p[0]);
        char fd[24];
        snprintf(fd, sizeof fd, "%d", p[1]);
        int log = open("/tmp/display.log", O_CREAT|O_WRONLY|O_TRUNC, 0600);
        if (log < 0 || dup2(log, 2) < 0 || dup2(log, 1) < 0) _exit(44);
        close(log);
        char *env[] = {"PATH=/usr/bin:/bin", "DISPLAY=", "LC_ALL=C", NULL};
        execle("/usr/bin/Xvfb", "Xvfb", "-displayfd", fd, "-auth", "/display.auth",
            "-nolisten", "tcp", "-screen", "0", "64x48x24", "-fp", "built-ins",
            "-noreset", "-extension", "GLX", "-extension", "MIT-SHM",
            "-extension", "XTEST", (char *)NULL, env);
        _exit(45);
    }
    close(p[1]);
    int result = client(p[0]);
    close(p[0]);
    int status;
    int stopped = kill(pid, SIGTERM);
    if (waitpid(pid, &status, 0) != pid || stopped || !WIFEXITED(status) || WEXITSTATUS(status)) {
        if (!result) result = 46;
    }
    if (result) {
        FILE *log = fopen("/tmp/display.log", "r");
        char buf[2048];
        if (log) fwrite(buf, 1, fread(buf, 1, sizeof buf, log), stderr);
    }
    return result;
}
#endif
'''


class GuiToolkit(unittest.TestCase):
    def prepare(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        home = work / 'home'
        home.mkdir()
        env = dict(ENV, TMPDIR=str(work), HOME=str(home))
        for name, package in [('reference', 'cairo'), ('gui', 'gtk+-3.0')]:
            flags = shlex.split(subprocess.check_output(
                CPU + ['pkg-config', '--cflags', '--libs', package], cwd=work,
                env=env, text=True, timeout=10))
            if name == 'gui':
                flags.append('-DGUEST')
            subprocess.run(CPU + ['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-x', 'c', '-',
                            '-o', name, *flags], cwd=work, env=env, input=SOURCE.encode(),
                           timeout=30, check=True)
        # FamilyWild, empty address and display, private random MIT cookie.
        (work / 'auth').write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
        args = ['--elf', '/gui', work / 'gui', '--file', '/display.auth', work / 'auth']
        for path in ['/usr/bin/Xvfb', '/bin/sh', '/usr/bin/xkbcomp']:
            self.assertTrue(Path(path).is_file(), path)
            args.extend(['--elf', path, path])
        (work / 'fonts.conf').write_text('<fontconfig><cachedir>/tmp</cachedir></fontconfig>')
        args.extend(['--file', '/fonts.conf', work / 'fonts.conf'])
        for path in METADATA:
            self.assertTrue(Path(path).is_file(), path)
            args.extend(['--file', path, path])
        for asset in ASSETS:
            path = XKB / asset
            self.assertTrue(path.is_file(), path)
            args.extend(['--file', path, path])
        native = subprocess.run(CPU + ['./reference'], cwd=work, env=env, capture_output=True,
                                timeout=5, check=True).stdout
        self.assertEqual(native, EXPECTED)
        return work, args, native

    def test_native_control(self):
        work, _, _ = self.prepare()
        bad = subprocess.run(CPU + ['./reference', 'corrupt'], cwd=work,
                             env=dict(ENV, HOME=str(work / 'home'), TMPDIR=str(work)),
                             capture_output=True, timeout=5)
        self.assertEqual((bad.returncode, bad.stdout), (11, b''))

    def test_linux_abi(self):
        work, args, native = self.prepare()
        result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '1024',
                                 '--wall-ms', '120000', *args,
                                 *[arg for item in GUEST_ENV for arg in ('--env', item)],
                                 '--', '/gui'],
                                cwd=work, env=ENV, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=150)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'),
                         result.stderr)


if __name__ == '__main__':
    unittest.main()
