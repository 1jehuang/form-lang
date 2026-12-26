"""A bounded local-console challenge. The guest gets no input via a host TTY."""
import re
import secrets

# Never use host/user keys, arbitrary qcodes, guest content, or a command
# line as input.  Keep a literal mistake separate from the answer alphabet.
_ALPHABET = 'abcdefghijklmnopqrstuvwyz'
ARMED = b'FORM TTY ARMED'


class Prompt:
    def __init__(self):
        self._letters = ''.join(secrets.SystemRandom().sample(_ALPHABET, 4))

    @property
    def answer(self):
        s = self._letters
        if (type(s) is not str or not re.fullmatch('[a-wyz]{4}', s)
                or len(set(s)) != 4):
            raise ValueError('invalid terminal challenge')
        return s[:2] + s[2].upper() + s[3]

    def events(self):
        a, b, c, d = self.answer.lower()
        def key(k, down):
            return dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))

        def tap(k):
            return key(k, True), key(k, False)

        return [*tap(a), *tap(b), *tap('x'), *tap('backspace'),
                key('shift', True), *tap(c), key('shift', False), *tap(d), *tap('ret')]

    def receipt(self, data):
        rows = [row for row in data.splitlines()
                if row.startswith((b'FORM TTY', b'FORM CONTROL'))]
        if rows != [ARMED, b'FORM TTY LINE ' + self.answer.encode(), b'FORM CONTROL DONE']:
            raise ValueError('inconsistent interactive console receipt')
        return self.answer


# A real shell in a systemd service.  Static contents on both systems;
# only the monitor knows the expected line. No eval, exec of guest input,
# or characters supplied on the serial or debug channels.
OPEN = b'''#!/bin/sh
set -eu
[ "$PPID" = 1 ] && [ "$$" -gt 1 ] || exit 1
[ -c /dev/tty1 ] && [ -c /dev/tty0 ] || exit 1
exec 3<>/dev/tty1 4<>/dev/tty0
[ -t 3 ] && [ -t 4 ] || exit 1
'''

EDIT = b'''printf 'tty> ' >&3
echo FORM TTY ARMED > /dev/console
IFS= read -r answer <&3 || exit 1
case "$answer" in [a-z][a-z][A-Z][a-z]) ;; *) exit 1 ;; esac
printf 'OK %s\n' "$answer" >&4
printf 'FORM TTY LINE %s\n' "$answer" > /dev/console
echo FORM CONTROL DONE > /dev/console
'''

COMMAND = OPEN + EDIT
