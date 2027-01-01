"""Exercise a fresh, admitted, disposable Arch VM through keyboard and pixels."""
import secrets
import time

if __package__:
    from . import arch_console as console, fb_foot, test_fb_foot, text_screen
else:
    import arch_console as console, fb_foot, test_fb_foot, text_screen


def _wait(m, check, why):
    end = time.monotonic() + 30
    while time.monotonic() < end:
        image = console.frame(m)
        if check(image):
            return image
        time.sleep(.1)
    raise ValueError('niri-desk: ' + why)


def _viewport(image):
    """Expected centered 16:10 desktop in the firmware mode, without pitch padding."""
    width, height = text_screen.geometry(image)
    w, h = min(width, height * 8 // 5), min(height, width * 5 // 8)
    left, top = (width - w) // 2, (height - h) // 2
    offset = len(image) - 3 * width * height + 3 * (top * width + left)

    def row(y):
        pos = offset + 3 * width * y
        return image[pos:pos + 3 * w]
    return w, h, row


def _visible(image, half=False):
    w, h, row = _viewport(image)
    # Niri's focus ring and the Foot background, not a black Xvfb root.
    mid = row(h // 2)
    fraction = mid.count(fb_foot.BACKGROUND) / w
    if half and not .42 < fraction < .55:
        return False
    if not half and fraction < .9:
        return False
    if mid.count(bytes.fromhex('62b6df')) < 2:
        return False
    # The terminal must contain text in its first few lines.
    return sum(row(y).count(bytes.fromhex('e8edf5')) for y in range(h // 32, h // 8)) >= 20


def _marker(image, color=(91, 168, 230)):
    w, h, row = _viewport(image)
    stripe = bytes(color) * (w // 24)
    return sum(stripe in row(y)[3 * (w * 4 // 5):] for y in range(h * 7 // 8, h)) >= h // 100


def exercise(m):
    """The caller owns firmware admission, the QMP deadline and no-log checks."""
    lines = [console.BANNER, console.HELP]

    def prompt(why):
        def match(image):
            try:
                text_screen._check(image, (*lines, console.PROMPT))
                return True
            except ValueError:
                return False
        return _wait(m, match, why)

    def command(line, *output):
        test_fb_foot._line(m, line)
        lines.extend((console.PROMPT + line, *output))
        return prompt('console command failed: ' + line)

    prompt('not at fresh console')
    before = command('saved=$(stty -g)')
    test_fb_foot._line(m, 'niri-desk')
    lines.append(console.PROMPT + 'niri-desk')
    initial = _wait(m, _visible, 'no focused Foot prompt')
    # Require a real Niri IPC round trip and its effect on the displayed
    # window, not just a shell prompt or a working framebuffer transport.
    test_fb_foot._line(m, 'echo Xkb9:$TERM >result')
    test_fb_foot._line(m, 'niri msg action set-column-width 50% && echo half >>result')
    narrow = _wait(m, lambda image: _visible(image, half=True), 'no half-width window')
    test_fb_foot._line(m, 'niri msg action set-column-width 100% && echo full >>result')
    _wait(m, _visible, 'window did not expand')
    # Create a fresh source only after boot. The second terminal must both
    # read it in the shared workspace and retrieve exactly those bytes over
    # guest-local TCP. Nothing is served or fetched on the host.
    tag = secrets.token_hex(6)
    test_fb_foot._line(m, 'echo $$ >first')
    test_fb_foot._line(m, rf"printf '\043 {tag}\n' >scratch.form && cat /demo.form >>scratch.form")
    test_fb_foot._line(m, 'form --check --kind rows /demo.form >/dev/null && echo checked >>result')
    test_fb_foot._line(m, r"printf '\e7\e[999;999H\e[10D\e[48;2;91;168;230m        \e[0m\e8\n'")
    painted = _wait(m, lambda image: _visible(image) and _marker(image),
                    'no lower-right truecolor response')
    if _marker(initial) or _marker(narrow):
        raise ValueError('niri-desk: stale marker')
    # Launch an independent terminal from the compositor. The first
    # terminal's marker must follow focus, not just a viewport repaint.
    def focus(key, marked):
        m.cmd('send-key', keys=[dict(type='qcode', data=k) for k in ('alt', key)],
              **{'hold-time': 30})
        return _wait(m, lambda image: _visible(image) and _marker(image) == marked,
                     'no window focus change after Alt+' + key)

    test_fb_foot._line(m, 'preview scratch.form')
    second = focus('ret', False)
    test_fb_foot._line(m, 'test $$ -ne "$(cat first)" && '
                          'form --check --kind rows scratch.form >/dev/null && echo shared >>result')
    url = 'http://127.0.0.1:8080/'
    test_fb_foot._line(m, f'curl -fsS {url}scratch.form >copy.form && diff scratch.form copy.form && '
                          'form --check --kind rows copy.form >/dev/null && head -1 copy.form >>result')
    test_fb_foot._line(m, f'curl -sf {url}missing.txt; echo missing=$? >>result')
    focus('left', True)
    focus('right', False)
    test_fb_foot._line(m, 'exit')
    _wait(m, lambda image: _visible(image) and _marker(image), 'no original terminal after exit')
    m.cmd('send-key', keys=[dict(type='qcode', data=k) for k in ('ctrl', 'c')], **{'hold-time': 30})
    time.sleep(.1)
    test_fb_foot._line(m, f'curl -sf {url}scratch.form; echo stopped=$? >>result')
    # Wait for the first shell to actually execute the stopped-port check
    # before ending its desktop. The original marker cannot satisfy this.
    test_fb_foot._line(m, r"printf '\e7\e[999;999H\e[10D\e[48;2;230;168;91m        \e[0m\e8\n'")
    _wait(m, lambda image: _marker(image, (230, 168, 91)), 'no command after interrupt')
    m.cmd('send-key', keys=[dict(type='qcode', data='f12')], **{'hold-time': 25})
    restored = prompt('F12 did not restore the console')
    width, height = text_screen.geometry(before)
    if any(text_screen.geometry(i) != (width, height) for i in (initial, narrow, painted, second, restored)):
        raise ValueError('niri-desk: framebuffer geometry changed')
    if test_fb_foot._outside(before) != test_fb_foot._outside(restored):
        raise ValueError('niri-desk: framebuffer changed outside the text console')
    command('echo $?', '0')
    command('test -n "$saved" && test "$saved" = "$(stty -g)" && echo restored', 'restored')
    command('if test -e /tmp/form-niri; then echo dirty; else echo clean; fi', 'clean')
    command('cat result', 'Xkb9:foot', 'half', 'full', 'checked', 'shared',
            f'# {tag}', 'missing=22', 'stopped=7')
    return dict(width=width, height=height, truecolor=True, keyboard='evdev-us',
                niri_resize=True, two_terminals=True, form_checked=True, local_http=True,
                stty_restored=True, vt_restored=True)
