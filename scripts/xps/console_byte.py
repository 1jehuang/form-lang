"""No-echo byte input followed by the existing, visible line editor test."""
import re
import secrets

if __package__:
    from . import console_line
else:
    import console_line

READY = b'FORM TTY BYTE MODE'


class Prompt(console_line.Prompt):
    def __init__(self):
        super().__init__()
        choices = [c for c in 'abcdefghijklmnopqrstuvwyz' if c not in self._letters]
        self._key = ''.join(secrets.SystemRandom().sample(choices, 4))

    @property
    def token(self):
        s = self._key
        if (type(s) is not str or not re.fullmatch('[a-wyz]{4}', s)
                or len(set(s + self.answer.lower())) != 8):
            raise ValueError('invalid byte challenge')
        return s

    def initial(self):
        a, b, c, d = self.token
        def event(k, down):
            return dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))

        def tap(k):
            return event(k, True), event(k, False)

        # Seven input bytes, including three would-be line editing keys.
        # Never send Return here: a canonical reader cannot finish the probe.
        return [*tap(a), *tap(b), event('ctrl', True), *tap('d'), *tap('u'),
                event('ctrl', False), *tap('backspace'), *tap(c), *tap(d)]

    def receipt(self, data):
        rows = [line for line in data.replace(b'\r\n', b'\n').split(b'\n')
                if b'FORM TTY' in line or b'FORM CONTROL' in line]
        if rows != [READY, b'FORM TTY BYTES ' + self.token.encode(), console_line.ARMED,
                    b'FORM TTY LINE ' + self.answer.encode(), b'FORM CONTROL DONE']:
            raise ValueError('inconsistent byte or line receipt')
        return self.answer


# This static program runs only in a disposable guest. Keep the byte
# answer off tty0/1. Check that the other descriptor sees the new mode,
# then restore the exact initial attributes before the visible challenge.
COMMAND = console_line.OPEN + br'''saved=$(/usr/bin/stty -g <&3)
/usr/bin/stty -icanon -echo min 1 time 0 <&3
[ "$(/usr/bin/stty -g <&4)" != "$saved" ] || exit 1
echo FORM TTY BYTE MODE > /dev/console
v=$(/usr/bin/head -c 7 <&4)
sep=$(printf '\004\025\177')
case "$v" in [a-z][a-z]"$sep"[a-z][a-z]) ;; *) exit 1 ;; esac
/usr/bin/stty "$saved" <&4
[ "$(/usr/bin/stty -g <&3)" = "$saved" ] || exit 1
printf 'FORM TTY BYTES %s%s\n' "${v%"$sep"*}" "${v#*"$sep"}" > /dev/console
''' + console_line.EDIT
