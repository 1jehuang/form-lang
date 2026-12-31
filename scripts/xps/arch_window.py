"""GTK viewer for the private EFI guest. No host terminal, clipboard or display socket in the VM."""
import time

if __package__:
    from . import text_screen
else:
    import text_screen


# Linux GTK hardware keycodes are evdev + 8 on XKB. Only expose a US AT
# subset. Never translate arbitrary key names, clipboard text or host hotkeys
# to monitor commands. Keep modifiers down until their actual release.
_KEYS = dict(enumerate(('esc ' + ' '.join('1234567890') + ' minus equal backspace tab '
                        + ' '.join('qwertyuiop') + ' bracket_left bracket_right ret ctrl '
                        + ' '.join('asdfghjkl') + ' semicolon apostrophe grave_accent shift backslash '
                        + ' '.join('zxcvbnm') + ' comma dot slash shift_r asterisk alt spc caps_lock '
                        + ' '.join('f' + str(i) for i in range(1, 11))).split(), 1))
_KEYS.update({87: 'f11', 88: 'f12', 96: 'kp_enter', 97: 'ctrl_r', 100: 'alt_r', 102: 'home',
              103: 'up', 104: 'pgup', 105: 'left', 106: 'right', 107: 'end', 108: 'down',
              109: 'pgdn', 110: 'insert', 111: 'delete'})


class Keys:
    def __init__(self, monitor):
        self.monitor = monitor
        self.down = {}

    def send(self, hardware, pressed):
        code = hardware - 8
        if code not in _KEYS or (not pressed and code not in self.down):
            return
        self.monitor.cmd('input-send-event', events=[dict(type='key', data=dict(
            down=pressed, key=dict(type='qcode', data=_KEYS[code])))])
        if pressed:
            self.down[code] = None
        else:
            del self.down[code]

    def release(self):
        # A lost focus can swallow a release (e.g. Alt-Tab).
        for code in reversed(tuple(self.down)):
            self.send(code + 8, False)


def viewport(ppm):
    """Zoom the 80x25 console only when the rest of the GOP is blank."""
    w, h = text_screen.geometry(ppm)
    body = ppm[-w*h*3:]
    stride = 3*w
    if (not body[:48*stride].strip(b'\0') and not body[448*stride:].strip(b'\0') and
            all(not body[y+1920:y+stride].strip(b'\0') for y in range(48*stride, 448*stride, stride))):
        return 640, 400, b''.join(body[y:y+1920] for y in range(48*stride, 448*stride, stride))
    return w, h, body


def preflight(tape):
    """Only a complete, unambiguous firmware line is a test result."""
    if tape.count(b'Form check: ') != 1:
        return None
    for word, result in ((b'PASS', 'passed'), (b'FAIL', 'failed')):
        if b'Form check: ' + word + b'. Key to return.' in tape:
            return 'Preflight ' + result + '.'
    return None


def require_display():
    import gi
    gi.require_version('Gtk', '3.0')
    gi.require_version('Gdk', '3.0')
    from gi.repository import Gtk
    if not Gtk.init_check()[0]:
        raise SystemExit('No GTK display. Run --run from a graphical session.')


def show(monitor):
    require_display()
    from gi.repository import Gdk, GdkPixbuf, GLib, Gtk
    if __package__:
        from . import arch_console as console
    else:
        import arch_console as console

    window = Gtk.Window(title='Form  /  Arch RAM console')
    window.set_default_size(1024, 690)
    box = Gtk.Box(orientation=Gtk.Orientation.VERTICAL)
    window.add(box)
    bar = Gtk.Box(spacing=14, margin=10)
    start = Gtk.Button(label='Start guest')
    status = Gtk.Label(label='Read-only boot image. Guest files are temporary. No external network.')
    bar.pack_start(start, False, False, 0)
    bar.pack_start(status, False, False, 0)
    box.pack_start(bar, False, False, 0)
    display = Gtk.DrawingArea(can_focus=True)
    box.pack_start(display, True, True, 0)
    keys = Keys(monitor)
    pixels = None
    last = None
    error = None
    running = False
    restart = False
    timer = None

    def draw(widget, cr):
        cr.set_source_rgb(0, 0, 0)
        cr.paint()
        if pixels is not None:
            w, h = pixels.get_width(), pixels.get_height()
            x, y = widget.get_allocated_width(), widget.get_allocated_height()
            scale = min(x / w, y / h)
            cr.translate((x - w*scale) / 2, (y - h*scale) / 2)
            cr.scale(scale, scale)
            Gdk.cairo_set_source_pixbuf(cr, pixels, 0, 0)
            cr.paint()

    def attempt(fn):
        nonlocal error
        try:
            # Interactive sessions have no 75-second test deadline, but every
            # individual monitor call must still complete within a bounded time.
            monitor.limit = time.monotonic() + 3
            fn()
        except Exception as exc:
            error = exc
            window.destroy()
        return True

    def refresh():
        nonlocal last, pixels, running
        tape = monitor.tape()
        result = preflight(tape)
        if b'BdsDxe: failed to start' in tape:
            running = False
            if result:
                status.set_text(result + ' Returned to firmware without starting Form.')
            else:
                status.set_text('Firmware declined or cancelled the boot. Restart or close this window.')
            return
        # Before GOP selection the emulated VGA may still be in text mode.
        if console.WARNING not in tape:
            return
        if result:
            status.set_text(result + ' Press any key to return.')
        elif b'\x1b[2J' in tape.split(console.WARNING, 1)[1]:
            status.set_text('Form Kernel   |   Offline, RAM only. Closing this window discards all files.')
        else:
            status.set_text('T to test and return. R then Enter to leave firmware. Esc cancels.')
        ppm = console.frame(monitor)
        if ppm != last:
            last = ppm
            w, h, rgb = viewport(ppm)
            pixels = GdkPixbuf.Pixbuf.new_from_bytes(GLib.Bytes.new(rgb), GdkPixbuf.Colorspace.RGB,
                                                    False, 8, w, h, 3*w)
            display.queue_draw()

    def begin(button):
        nonlocal running, timer, restart
        if timer is not None:
            dialog = Gtk.MessageDialog(transient_for=window, modal=True,
                                       message_type=Gtk.MessageType.QUESTION,
                                       text='Discard this RAM session and restart?')
            dialog.format_secondary_text('All guest files will be lost. The next boot needs fresh consent.')
            dialog.add_button('Cancel', Gtk.ResponseType.CANCEL)
            dialog.add_button('Discard and restart', Gtk.ResponseType.OK)
            dialog.set_default_response(Gtk.ResponseType.CANCEL)
            answer = dialog.run()
            dialog.destroy()
            if answer == Gtk.ResponseType.OK:
                restart = True
                window.destroy()
            else:
                display.grab_focus()
            return
        button.set_label('Restart…')
        display.grab_focus()
        status.set_text('Starting firmware. Wait for the confirmation prompt.')
        running = True
        monitor.cmd('cont')
        timer = GLib.timeout_add(66, lambda: attempt(refresh) and running and error is None)

    def key(widget, event, pressed):
        if running:
            return attempt(lambda: keys.send(event.hardware_keycode, pressed))
        return False

    start.connect('clicked', lambda button: attempt(lambda: begin(button)))
    display.connect('draw', draw)
    window.connect('key-press-event', key, True)
    window.connect('key-release-event', key, False)
    window.connect('focus-out-event', lambda *args: attempt(keys.release) if running else False)
    window.connect('destroy', lambda *args: Gtk.main_quit())
    window.show_all()
    Gtk.main()
    if timer is not None and running and error is None:
        GLib.source_remove(timer)
    if error is not None:
        raise error
    return restart
