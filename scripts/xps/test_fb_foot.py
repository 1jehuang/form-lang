"""Interactive acceptance for a fresh, already admitted, disposable Arch VM."""
import time

if __package__:
    from . import fb_foot, text_screen
else:
    import fb_foot, text_screen


_KEYS = {' ': 'spc', '\n': 'ret', '-': 'minus', '/': 'slash', '.': 'dot',
         '\\': 'backslash', '[': 'bracket_left', "'": 'apostrophe', ';': 'semicolon',
         '=': 'equal', '>': 'shift dot', ':': 'shift semicolon', '$': 'shift 4',
         '(': 'shift 9', ')': 'shift 0', '&': 'shift 7', '?': 'shift slash',
         '"': 'shift apostrophe', '%': 'shift 5'}


def _line(m, line):
    for char in line + '\n':
        keys = ('shift ' + char.lower() if char.isupper() else _KEYS.get(char, char))
        m.cmd('send-key', keys=[dict(type='qcode', data=k) for k in keys.split()],
              **{'hold-time': 25})
        time.sleep(.05)


def _wait(m, check, what):
    if __package__:
        from .arch_console import frame
    else:
        from arch_console import frame
    end = time.monotonic() + 8
    while time.monotonic() < end:
        image = frame(m)
        if check(image):
            return image
        time.sleep(.06)
    raise ValueError('desk: ' + what)


def _outside(image):
    """All visible pixels outside the 80x25 text area. P6 omits pitch padding."""
    width, height = text_screen.geometry(image)
    pixels = image[-width * height * 3:]
    return b''.join(pixels[3 * (y * width + (640 if 48 <= y < 448 else 0)):
                           3 * (y + 1) * width] for y in range(height))


def _visible(image):
    width, height = text_screen.geometry(image)
    pixels = image[-width * height * 3:]
    bg = fb_foot.BACKGROUND
    # Require actual ink near the prompt as well as all four padded corners.
    for y in (2, height - 3):
        for x in (2, width - 3):
            off = 3 * (width * y + x)
            if pixels[off:off + 3] != bg:
                return False
    prompt = b''.join(pixels[y * 3 * width:y * 3 * width + 3 * 200] for y in range(48))
    return prompt.count(bg) < 200 * 48 - 200


def _bottom_right(image, marker):
    width, height = text_screen.geometry(image)
    # Last row of cells, eight columns left of the right edge. Keep each
    # scanline separate so two short runs cannot form a false marker.
    # Seven normal 16 px glyphs are too narrow for the XPS-size witness.
    if width >= 2880 and height >= 1800:
        marker *= 2
    ends = (len(image) - 3 * width * y for y in range(96))
    return sum(marker in image[end - 3 * 224:end] for end in ends) >= 8


def exercise(m):
    """Check pixels, real PTY/evdev input, Bash, the Form CLI and VT restoration.

    The caller owns firmware admission, disposable KVM lifetime and the no-log
    assertions. Only input events and screen pixels cross the VM boundary.
    """
    if __package__:
        from . import arch_console as console
    else:
        import arch_console as console
    lines = [console.BANNER, console.HELP]

    def prompt(step):
        def match(image):
            try:
                text_screen._check(image, (*lines, console.PROMPT))
                return True
            except ValueError:
                return False
        return _wait(m, match, step)

    def command(line, *output):
        _line(m, line)
        lines.extend((console.PROMPT + line, *output))
        return prompt('console command failed')

    prompt('not at fresh console')
    before = command('saved=$(stty -g)')
    _line(m, 'desk')
    lines.append(console.PROMPT + 'desk')
    initial = _wait(m, _visible, 'no Foot prompt')
    # Shift and release, punctuation, a file, and the terminal's own TERM.
    _line(m, 'echo Xkb9:$TERM >result')
    _line(m, 'form --check --kind rows /demo.form >/dev/null && echo checked >>result')
    _line(m, 'git config user.email >>result')
    # Require Bash printf -> Foot SGR truecolor -> Wayland shm -> GOP. Plain
    # input echo, a stale prompt and a cursor-only repaint cannot satisfy this.
    _line(m, r"printf '\e7\e[999;999H\e[8D\e[48;2;91;168;230m       \e[0m\e8\n'")
    marker = bytes((91, 168, 230)) * 40
    painted = _wait(m, lambda image: _visible(image) and _bottom_right(image, marker),
                    'missing lower-right truecolor response')
    if marker in initial or painted == initial:
        raise ValueError('desk: no distinct client frame')
    _line(m, 'exit')
    restored = prompt('terminal was not restored')
    width, height = text_screen.geometry(before)
    if any(text_screen.geometry(i) != (width, height) for i in (initial, painted, restored)):
        raise ValueError('desk: framebuffer geometry changed')
    if _outside(before) != _outside(restored):
        raise ValueError('desk: framebuffer changed outside the text console')
    command('echo $?', '0')
    command('test -n "$saved" && test "$saved" = "$(stty -g)" && echo restored', 'restored')
    command('cat result', 'Xkb9:foot', 'checked', 'offline@localhost')
    return dict(width=width, height=height, truecolor=True,
                keyboard='evdev-us', form_checked=True, stty_restored=True, vt_restored=True)
