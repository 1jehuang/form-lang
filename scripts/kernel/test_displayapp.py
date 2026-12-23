"""Guest-only Xvfb. Native control is a software raster, not a host X server."""
from pathlib import Path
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
EXPECTED = (b'......\n..###.\n..###.\n......\n')
SOURCE = r'''
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <xcb/xcb.h>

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
#ifndef GUEST
// No socket or exec code is compiled into the native reference.
int main(int argc, char **argv) {
    (void)argv;
    uint32_t raster[24];
    for (int i=0; i<24; i++)
        raster[i] = i/6 >= 1 && i/6 <= 2 && i%6 >= 2 && i%6 <= 4 ? 0xabcdef : 0x123456;
    if (argc > 1) raster[8] ^= 1;
    return report(raster);
}
#else
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <unistd.h>

static int draw(xcb_connection_t *c) {
    if (xcb_connection_has_error(c)) return 20;
    const xcb_setup_t *setup = xcb_get_setup(c);
    xcb_screen_iterator_t it = xcb_setup_roots_iterator(setup);
    if (it.rem != 1 || setup->image_byte_order != XCB_IMAGE_ORDER_LSB_FIRST ||
        it.data->root_depth != 24 || it.data->width_in_pixels != 64 ||
        it.data->height_in_pixels != 48) return 21;
    xcb_window_t root = it.data->root;
    xcb_gcontext_t gc = xcb_generate_id(c);
    uint32_t bg = 0x123456, fg = 0xabcdef;
    xcb_rectangle_t area = {10, 10, 6, 4}, rect = {12, 11, 3, 2};
    if (xcb_request_check(c, xcb_create_gc_checked(c, gc, root, XCB_GC_FOREGROUND, &bg)) ||
        xcb_request_check(c, xcb_poly_fill_rectangle_checked(c, root, gc, 1, &area)) ||
        xcb_request_check(c, xcb_change_gc_checked(c, gc, XCB_GC_FOREGROUND, &fg)) ||
        xcb_request_check(c, xcb_poly_fill_rectangle_checked(c, root, gc, 1, &rect))) return 22;
    xcb_get_image_reply_t *r = xcb_get_image_reply(c, xcb_get_image(c,
        XCB_IMAGE_FORMAT_Z_PIXMAP, root, 10, 10, 6, 4, 0xffffff), NULL);
    uint32_t pixels[24];
    if (!r || r->depth != 24 || xcb_get_image_data_length(r) != sizeof pixels) return 23;
    memcpy(pixels, xcb_get_image_data(r), sizeof pixels);
    free(r);
    return report(pixels);
}

static int client(int ready, char *cookie) {
    unsigned number = 0, n = 0;
    char ch;
    do {
        if (read(ready, &ch, 1) != 1) return 30;
        if (ch == '\n') break;
        if (++n > 5 || ch < '0' || ch > '9') return 31;
        number = number*10 + ch-'0';
    } while (1);
    if (!n) return 32;
    struct sockaddr_un addr = {.sun_family=AF_UNIX};
    snprintf(addr.sun_path, sizeof addr.sun_path, "/tmp/.X11-unix/X%u", number);
    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0 || connect(fd, (struct sockaddr *)&addr, sizeof addr)) return 33;
    xcb_auth_info_t auth = {18, "MIT-MAGIC-COOKIE-1", 16, cookie};
    xcb_connection_t *c = xcb_connect_to_fd(fd, &auth);
    int result = draw(c);
    xcb_disconnect(c);
    return result;
}

int main(void) {
    char cookie[16];
    FILE *f = fopen("/display.auth", "rb");
    if (!f || fseek(f, -16, SEEK_END) || fread(cookie, 1, 16, f) != 16 || fclose(f)) return 40;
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
    int result = client(p[0], cookie);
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


class DisplayApp(unittest.TestCase):
    def prepare(self):
        tmp = tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent)
        self.addCleanup(tmp.cleanup)
        work = Path(tmp.name)
        env = dict(ENV, TMPDIR=str(work))
        for name, flags in [('reference', []), ('display', ['-DGUEST', '-lxcb'])]:
            subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-x', 'c', '-',
                            '-o', name, *flags], cwd=work, env=env, input=SOURCE.encode(),
                           timeout=30, check=True)
        # FamilyWild, empty address and display, private random MIT cookie.
        (work / 'auth').write_bytes(b'\xff\xff\0\0\0\0\0\x12MIT-MAGIC-COOKIE-1\0\x10' + secrets.token_bytes(16))
        args = ['--elf', '/display', work / 'display', '--file', '/display.auth', work / 'auth']
        for path in ['/usr/bin/Xvfb', '/bin/sh', '/usr/bin/xkbcomp']:
            self.assertTrue(Path(path).is_file(), path)
            args.extend(['--elf', path, path])
        for asset in ASSETS:
            path = XKB / asset
            self.assertTrue(path.is_file(), path)
            args.extend(['--file', path, path])
        native = subprocess.run(['./reference'], cwd=work, env=env, capture_output=True,
                                timeout=5, check=True).stdout
        self.assertEqual(native, EXPECTED)
        return work, args, native

    def test_native_control(self):
        work, _, _ = self.prepare()
        bad = subprocess.run(['./reference', 'corrupt'], cwd=work, env=ENV,
                             capture_output=True, timeout=5)
        self.assertEqual((bad.returncode, bad.stdout), (11, b''))

    def test_linux_abi(self):
        work, args, native = self.prepare()
        result = subprocess.run([KERNEL, '--kvm', '--report', '--memory', '1024',
                                 '--wall-ms', '90000', *args, '--env', 'DISPLAY=', '--', '/display'],
                                cwd=work, env=ENV, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=110)
        self.assertEqual((result.returncode, result.stdout),
                         (0, b'Form Kernel: x86_64\n' + native + b'\nForm Kernel: exit 0x0 \n'),
                         result.stderr)


if __name__ == '__main__':
    unittest.main()
