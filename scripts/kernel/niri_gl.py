"""Host-only presentation for the live Niri viewer. The guest still renders in software.

GtkGLArea owns the desktop GL context and draw framebuffer. Attach a persistent
RGB texture to a separate *read* framebuffer, upload changed BGRX rows, and let
GL scale and flip them in one blit. No window-system, DRM or guest GL handles.
"""
import ctypes as C


# Desktop OpenGL 3.2 (glcorearb.h). Use GLVND's context dispatch for both GTK
# backends and for the isolated EGL test. No PyOpenGL dependency.
TEXTURE_2D, RGB8, BGRA, UNSIGNED_BYTE = 0x0DE1, 0x8051, 0x80E1, 0x1401
READ_FRAMEBUFFER, READ_BINDING = 0x8CA8, 0x8CAA
COLOR_ATTACHMENT0, FRAMEBUFFER_COMPLETE = 0x8CE0, 0x8CD5
COLOR_BUFFER_BIT, LINEAR = 0x4000, 0x2601


def _bind(lib, name, result, *args):
    fn = getattr(lib, name)
    fn.restype, fn.argtypes = result, args
    return fn


def _gl():
    lib = C.CDLL('libOpenGL.so.0')
    u, i, f, p = C.c_uint, C.c_int, C.c_float, C.c_void_p
    _bind(lib, 'glGetString', C.c_char_p, u)
    _bind(lib, 'glGetError', u)
    _bind(lib, 'glGetIntegerv', None, u, C.POINTER(i))
    for kind in ('Textures', 'Framebuffers'):
        _bind(lib, 'glGen' + kind, None, i, C.POINTER(u))
        _bind(lib, 'glDelete' + kind, None, i, C.POINTER(u))
    _bind(lib, 'glBindTexture', None, u, u)
    _bind(lib, 'glBindBuffer', None, u, u)
    _bind(lib, 'glPixelStorei', None, u, i)
    _bind(lib, 'glTexImage2D', None, u, i, i, i, i, i, u, u, p)
    _bind(lib, 'glTexSubImage2D', None, u, i, i, i, i, i, u, u, p)
    _bind(lib, 'glBindFramebuffer', None, u, u)
    _bind(lib, 'glFramebufferTexture2D', None, u, u, u, u, i)
    _bind(lib, 'glCheckFramebufferStatus', u, u)
    _bind(lib, 'glClearColor', None, f, f, f, f)
    _bind(lib, 'glClear', None, u)
    _bind(lib, 'glBlitFramebuffer', None, i, i, i, i, i, i, i, i, u, u)
    return lib


def _placement(width, height, w, h):
    scale = min(w / width, h / height)
    return scale, (w - scale * width) / 2, (h - scale * height) / 2


class _Texture:
    """All calls require the same current GL context, on the GTK thread."""
    def __init__(self, pixels, width, height):
        self.width, self.height = width, height
        # Pin the decoder's fixed-size bytearray for direct uploads.
        self.data = (C.c_ubyte * (4 * width * height)).from_buffer(pixels)
        self.dirty = bytearray(height)
        gl = self.gl = _gl()
        renderer = gl.glGetString(0x1F01)  # GL_RENDERER
        if not renderer:
            raise RuntimeError('no current GL renderer')
        self.renderer = renderer.decode(errors='replace')
        self.texture, self.fbo = C.c_uint(), C.c_uint()
        old = C.c_int()
        gl.glGetIntegerv(READ_BINDING, old)
        gl.glGenTextures(1, self.texture)
        gl.glGenFramebuffers(1, self.fbo)
        try:
            self._bind_upload()
            # RGB8 discards X, which is padding, not premultiplied alpha.
            gl.glTexImage2D(TEXTURE_2D, 0, RGB8, width, height, 0, BGRA, UNSIGNED_BYTE, self.data)
            gl.glBindFramebuffer(READ_FRAMEBUFFER, self.fbo)
            gl.glFramebufferTexture2D(READ_FRAMEBUFFER, COLOR_ATTACHMENT0, TEXTURE_2D, self.texture, 0)
            status = gl.glCheckFramebufferStatus(READ_FRAMEBUFFER)
            self._check()
            if status != FRAMEBUFFER_COMPLETE:
                raise RuntimeError(f'incomplete read framebuffer {status:#x}')
        except Exception:
            self.close()
            raise
        finally:
            gl.glBindTexture(TEXTURE_2D, 0)
            gl.glBindFramebuffer(READ_FRAMEBUFFER, old.value)

    def _check(self):
        error = self.gl.glGetError()
        if error:
            raise RuntimeError(f'OpenGL error {error:#x}')

    def _bind_upload(self):
        # Establish the exact bounds of GL client-memory reads even if GTK
        # has used a pixel unpack buffer, skips, or a different row stride.
        gl = self.gl
        gl.glBindBuffer(0x88EC, 0)  # GL_PIXEL_UNPACK_BUFFER
        for param in (0x0CF2, 0x0CF3, 0x0CF4):  # UNPACK_ROW_LENGTH, SKIP_ROWS, SKIP_PIXELS
            gl.glPixelStorei(param, 0)
        gl.glPixelStorei(0x0CF5, 4)  # GL_UNPACK_ALIGNMENT
        gl.glBindTexture(TEXTURE_2D, self.texture)

    def damage(self, y, rows):
        if not 0 <= y < y + rows <= self.height:
            raise ValueError('invalid damaged rows')
        self.dirty[y:y + rows] = b'\1' * rows

    def render(self, w, h):
        gl = self.gl
        # A bounded row map merges overlapping strips, including when GTK
        # delays a render, without uploading clean gaps or copying pixels.
        start = self.dirty.find(1)
        if start >= 0:
            self._bind_upload()
            while start >= 0:
                end = self.dirty.find(0, start)
                if end < 0:
                    end = self.height
                gl.glTexSubImage2D(TEXTURE_2D, 0, 0, start, self.width, end - start,
                                   BGRA, UNSIGNED_BYTE, C.byref(self.data, 4 * self.width * start))
                start = self.dirty.find(1, end)
            gl.glBindTexture(TEXTURE_2D, 0)
            self.dirty[:] = bytes(self.height)

        scale, x, y = _placement(self.width, self.height, w, h)
        left, top = round(x), h - round(y)
        right = left + max(1, round(self.width * scale))
        bottom = top - max(1, round(self.height * scale))
        old = C.c_int()
        gl.glGetIntegerv(READ_BINDING, old)
        gl.glBindFramebuffer(READ_FRAMEBUFFER, self.fbo)
        gl.glClearColor(0.08, 0.08, 0.08, 1)
        gl.glClear(COLOR_BUFFER_BIT)
        gl.glBlitFramebuffer(0, 0, self.width, self.height, left, top, right, bottom,
                             COLOR_BUFFER_BIT, LINEAR)
        gl.glBindFramebuffer(READ_FRAMEBUFFER, old.value)
        self._check()

    def close(self):
        self.gl.glDeleteFramebuffers(1, self.fbo)
        self.gl.glDeleteTextures(1, self.texture)
        self.fbo.value = self.texture.value = 0


class Presenter:
    """A stable event target around GLArea or, on failure, a Cairo DrawingArea."""
    def __init__(self, pixels, width, height, on_status):
        import gi
        gi.require_version('Gtk', '3.0')
        from gi.repository import Gtk

        if width <= 0 or height <= 0 or len(pixels) != 4 * width * height:
            raise ValueError('invalid viewer framebuffer')
        self.pixels, self.width, self.height = pixels, width, height
        self.status = 'host GL pending'
        self._on_status = on_status
        self._surface = self._texture = None
        self._fallback_id = 0
        self.widget = Gtk.EventBox()
        self.widget.set_above_child(True)
        self.widget.connect('destroy', self._destroy)
        try:
            self._area = Gtk.GLArea()
            self._area.set_use_es(False)
            self._area.set_required_version(3, 2)
            self._area.set_auto_render(False)
            self._area.connect('realize', self._realize)
            self._area.connect('render', self._render)
            self._area.connect('unrealize', self._unrealize)
            self.widget.add(self._area)
        except (AttributeError, RuntimeError) as exc:
            self._fallback(str(exc))

    def placement(self):
        return _placement(self.width, self.height, self.widget.get_allocated_width(),
                          self.widget.get_allocated_height())

    def flush(self):
        if self._surface is not None:
            self._surface.flush()

    def damage(self, x, y, width, height):
        if not (0 <= x < x + width <= self.width and 0 <= y < y + height <= self.height):
            raise ValueError('invalid viewer damage')
        if self._surface is not None:
            self._surface.mark_dirty_rectangle(x, y, width, height)
            self._area.queue_draw()
        else:
            if self._texture is not None:
                self._texture.damage(y, height)
            self._area.queue_render()

    def _realize(self, area):
        # A context creation failure prevents GTK from ever emitting render.
        error = area.get_error()
        if error or not area.get_context():
            self._fail(str(error or 'no GL context'))

    def _render(self, area, context):
        if self._fallback_id:
            return True
        first = self._texture is None
        try:
            if first:
                if context.get_use_es():
                    raise RuntimeError('desktop OpenGL unavailable')
                self._texture = _Texture(self.pixels, self.width, self.height)
            factor = area.get_scale_factor()
            self._texture.render(area.get_allocated_width() * factor,
                                 area.get_allocated_height() * factor)
        except Exception as exc:
            self._fail(str(exc))
            return True
        if first:
            renderer = self._texture.renderer
            software = ('llvmpipe', 'softpipe', 'swrast', 'swiftshader', 'software rasterizer')
            label = ' (software)' if any(s in renderer.lower() for s in software) else ''
            self.status = f'host OpenGL{label}: {renderer}'
            self._on_status(self.status)
        return True

    def _unrealize(self, area):
        from gi.repository import Gdk
        texture, self._texture = self._texture, None
        if texture is not None:
            area.make_current()
            if not area.get_error() and Gdk.GLContext.get_current() == area.get_context():
                texture.close()

    def _fail(self, reason):
        from gi.repository import GLib
        # Never replace a child inside its realize or render emission.
        if not self._fallback_id:
            self._fallback_id = GLib.idle_add(self._fallback, reason)

    def _destroy(self, widget):
        from gi.repository import GLib
        if self._fallback_id:
            GLib.source_remove(self._fallback_id)
            self._fallback_id = 0

    def _fallback(self, reason):
        import cairo
        from gi.repository import Gtk
        self._fallback_id = 0
        child = self.widget.get_child()
        if child is not None:
            child.destroy()
        self._surface = cairo.ImageSurface.create_for_data(
            self.pixels, cairo.FORMAT_RGB24, self.width, self.height, self.width * 4)
        self._area = Gtk.DrawingArea()
        self._area.connect('draw', self._draw)
        self.widget.add(self._area)
        self._area.show()
        self.status = f'host Cairo (software): {reason}'
        self._on_status(self.status)
        return False

    def _draw(self, widget, cr):
        scale, x, y = self.placement()
        cr.set_source_rgb(0.08, 0.08, 0.08)
        cr.paint()
        cr.translate(x, y)
        cr.scale(scale, scale)
        cr.set_source_surface(self._surface)
        cr.paint()
