"""Mesa surfaceless pixel tests and a private GTK display, never the user's screen."""
from contextlib import closing, contextmanager
import ctypes as C
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest

import niri_gl as view


@contextmanager
def _offscreen(width, height):
    """EGL 1.5 + EGL_MESA_platform_surfaceless, desktop GL on a pbuffer."""
    egl = C.CDLL('libEGL.so.1')
    u, i, p = C.c_uint, C.c_int, C.c_void_p
    bind = view._bind
    bind(egl, 'eglGetError', u)
    bind(egl, 'eglGetPlatformDisplay', p, u, p, p)
    bind(egl, 'eglInitialize', u, p, p, p)
    bind(egl, 'eglBindAPI', u, u)
    bind(egl, 'eglChooseConfig', u, p, p, p, i, p)
    bind(egl, 'eglCreatePbufferSurface', p, p, p, p)
    bind(egl, 'eglCreateContext', p, p, p, p, p)
    bind(egl, 'eglMakeCurrent', u, p, p, p, p)
    bind(egl, 'eglDestroyContext', u, p, p)
    bind(egl, 'eglDestroySurface', u, p, p)
    bind(egl, 'eglTerminate', u, p)

    def check(fn, *args):
        result = fn(*args)
        if not result:
            raise RuntimeError(f'{fn.__name__} failed: EGL {egl.eglGetError():#x}')
        return result

    def attrs(*values):
        return (i * (len(values) + 1))(*values, 0x3038)  # EGL_NONE

    display = check(egl.eglGetPlatformDisplay, 0x31DD, None, None)  # SURFACELESS_MESA
    check(egl.eglInitialize, display, None, None)
    surface = context = None
    try:
        check(egl.eglBindAPI, 0x30A2)  # EGL_OPENGL_API
        config, count = p(), i()
        # PBUFFER_BIT, OPENGL_BIT, 8+ bits for each of RGBA.
        spec = attrs(0x3033, 1, 0x3040, 8, 0x3024, 8, 0x3023, 8, 0x3022, 8, 0x3021, 8)
        check(egl.eglChooseConfig, display, spec, C.byref(config), 1, C.byref(count))
        if count.value != 1:
            raise RuntimeError('no EGL RGBA pbuffer configuration')
        surface = check(egl.eglCreatePbufferSurface, display, config,
                        attrs(0x3057, width, 0x3056, height))
        context = check(egl.eglCreateContext, display, config, None,
                        attrs(0x3098, 3, 0x30FB, 2, 0x30FD, 1))  # OpenGL 3.2 core
        check(egl.eglMakeCurrent, display, surface, surface, context)
        yield egl, display
    finally:
        egl.eglMakeCurrent(display, None, None, None)
        if context:
            egl.eglDestroyContext(display, context)
        if surface:
            egl.eglDestroySurface(display, surface)
        egl.eglTerminate(display)


def _read(texture, width, height):
    texture.render(width, height)
    gl = texture.gl
    u, i = C.c_uint, C.c_int
    read = view._bind(gl, 'glReadPixels', None, i, i, i, i, u, u, C.c_void_p)
    data = (C.c_ubyte * (width * height * 4))()
    read(0, 0, width, height, 0x1908, view.UNSIGNED_BYTE, data)  # GL_RGBA
    texture._check()

    def pixel(x, y):
        start = 4 * ((height - 1 - y) * width + x)
        return tuple(data[start:start + 4])
    return pixel


class Offscreen(unittest.TestCase):
    def test_texture(self):
        # Odd stride in pixels, different color at every location, arbitrary X byte.
        def color(x, y):
            return 30 + x * 60, y * 60, 123, 255

        pixels = bytearray()
        for y in range(4):
            for x in range(3):
                r, g, b, _ = color(x, y)
                pixels.extend((b, g, r, x * 100))
        with _offscreen(13, 16), closing(view._Texture(pixels, 3, 4)) as tex:
            print('host GL:', tex.renderer, tex.gl.glGetString(0x1F02).decode())
            native = _read(tex, 3, 4)
            scaled = _read(tex, 13, 12)
            for y in range(4):
                for x in range(3):
                    self.assertEqual(native(x, y), color(x, y))
                    self.assertEqual(scaled(3 + 3*x, 1 + 3*y), color(x, y))
            border = (20, 20, 20, 255)
            self.assertEqual(scaled(1, 6), border)
            self.assertEqual(scaled(11, 6), border)
            self.assertAlmostEqual(scaled(4, 1)[0], 50, delta=1)  # linear, not nearest

            # Change all bytes but notify only disjoint, overlapping dirty rows.
            # The gap must keep its old pixels, including after a resize.
            pixels[:] = bytes((97, 21, 117, 0)) * 12
            tex.damage(2, 1)
            tex.damage(2, 2)
            tex.damage(0, 1)
            for y, rows in ((-1, 1), (4, 1), (0, 0), (3, 2)):
                with self.assertRaises(ValueError):
                    tex.damage(y, rows)
            changed = _read(tex, 3, 4)
            resized = _read(tex, 9, 16)
            for y in range(4):
                for x in range(3):
                    expected = color(x, y) if y == 1 else (117, 21, 97, 255)
                    self.assertEqual(changed(x, y), expected)
                    self.assertEqual(resized(1 + 3*x, 3 + 3*y), expected)
            self.assertEqual(resized(4, 1), border)
            self.assertEqual(resized(4, 14), border)
            # GL_INVALID_VALUE from a bad unpack alignment must not go unnoticed.
            tex.gl.glPixelStorei(0x0CF5, 3)
            with self.assertRaisesRegex(RuntimeError, 'OpenGL error 0x501'):
                tex.render(3, 4)
            tex._check()


class Widget(unittest.TestCase):
    def test_private_display(self):
        from test_niri_desktop import display
        with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp, \
                display(Path(tmp).resolve()) as env:
            # Force software GL only in the private Xvfb child, not in the
            # independent surfaceless test. Also test context creation failure.
            env.update(GDK_SCALE='2', LIBGL_ALWAYS_SOFTWARE='1', LP_NUM_THREADS='1')
            for mode in ('', 'disable'):
                child = subprocess.run([sys.executable, '-B', '-c',
                                        'from test_niri_gl import Widget; Widget().exercise()'],
                                       cwd=Path(__file__).resolve().parent, env=dict(env, GDK_GL=mode),
                                       capture_output=True, timeout=20)
                self.assertEqual(child.returncode, 0, child.stderr[-2000:])
                self.assertNotIn(b'Traceback', child.stderr)
                self.assertNotIn(b'CRITICAL', child.stderr)

    def exercise(self):
        import gi
        gi.require_version('Gtk', '3.0')
        gi.require_version('Gdk', '3.0')
        from gi.repository import Gtk, Gdk

        window = Gtk.Window()
        window.set_decorated(False)
        window.set_default_size(80, 80)
        red, blue = (165, 32, 44), (73, 91, 150)
        pixels = bytearray((*red[::-1], 0)) * 32
        statuses = []
        presenter = view.Presenter(pixels, 8, 4, statuses.append)
        window.add(presenter.widget)
        window.show_all()

        def wait(top, bottom):
            deadline = time.monotonic() + 4
            while time.monotonic() < deadline:
                while Gtk.events_pending():
                    Gtk.main_iteration_do(False)
                # Only the tiny synthetic window on the private Xvfb.
                bitmap = Gdk.pixbuf_get_from_window(window.get_window(), 0, 0, 80, 80)
                def sample(y):
                    start = (y * 2 * bitmap.get_rowstride() + 80 * bitmap.get_n_channels())
                    return tuple(bitmap.get_pixels()[start:start+3])
                actual = sample(10), sample(30), sample(50)
                if statuses and actual == ((20, 20, 20), top, bottom):
                    return
                time.sleep(.01)
            self.fail((statuses, actual))

        try:
            wait(red, red)
            self.assertEqual(presenter.placement(), (10, 0, 20))
            self.assertEqual(presenter.widget.get_scale_factor(), 2)
            target = presenter.widget.get_window()
            presenter.flush()
            pixels[:64] = bytes((*blue[::-1], 0)) * 16
            presenter.damage(0, 0, 8, 2)
            wait(blue, red)
            if os.getenv('GDK_GL') != 'disable':
                self.assertTrue(statuses[-1].startswith('host OpenGL (software):'), statuses)
                old = presenter._texture
                window.hide()
                window.unrealize()
                self.assertEqual(old.texture.value, 0)
                window.show_all()
                wait(blue, red)
                self.assertIsNot(presenter._texture, old)
                target = presenter.widget.get_window()
                # Fail the next GL frame. The fallback must keep both the
                # input window and the latest frame, without another damage.
                area = presenter.widget.get_child()
                area.make_current()
                presenter._texture.gl.glPixelStorei(0x0CF5, 3)
                pixels[64:] = bytes((*blue[::-1], 0)) * 16
                presenter.damage(0, 2, 8, 2)
                wait(blue, blue)
                self.assertIn('OpenGL error', statuses[-1])
            self.assertTrue(statuses[-1].startswith('host Cairo (software):'), statuses)
            self.assertEqual(target, presenter.widget.get_window())
        finally:
            window.destroy()


if __name__ == '__main__':
    unittest.main()
