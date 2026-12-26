"""A single Readline edit on a VM's keyboard. Input is data, never executed."""
if __package__:
    from . import console_line
else:
    import console_line


class Prompt(console_line.Prompt):
    record = b'FORM TTY EDIT '

    def events(self):
        a, b, c, d = self.answer.lower()

        def key(k, down):
            return dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))

        def tap(k):
            return key(k, True), key(k, False)

        # ad -> a|d -> axb|d -> a|xbd -> a|bd -> ab|d -> abC|d
        return [*tap(a), *tap(d), *tap('left'), *tap('x'), *tap(b),
                *tap('left'), *tap('left'), *tap('delete'), *tap('right'),
                key('shift', True), *tap(c), key('shift', False), *tap('ret')]

    def receipt(self, data):
        lines = data.replace(b'\r\n', b'\n').split(b'\n')
        if b'FORM TTY' in lines[-1] or b'FORM CONTROL' in lines[-1]:
            raise ValueError('truncated editor receipt')
        rows = [line for line in lines[:-1] if b'FORM TTY' in line or b'FORM CONTROL' in line]
        if rows != [console_line.ARMED, self.record + self.answer.encode(),
                    b'FORM TTY RESTORED', b'FORM CONTROL DONE']:
            raise ValueError('inconsistent editor receipt')
        return self.answer


# Executed only by the guest. The observer on the other terminal descriptor
# must see the transition before sending input, not merely the initial prompt.
COMMAND = console_line.OPEN + br'''export TERM=linux LC_ALL=C INPUTRC=/dev/null
saved=$(/usr/bin/stty -g <&3)
printf 'obsolete\033[' >&4
printf '2J\033[H' >&4
(
    n=0
    while [ "$n" -lt 32 ]; do
        state=$(/usr/bin/stty -g <&4)
        if [ "$state" != "$saved" ]; then
            IFS=: read -r flags out ctl local rest <<EOF
$state
EOF
            [ $((0x$flags & 256)) -eq 0 ] && [ $((0x$local & 10)) -eq 0 ] || exit 1
            echo FORM TTY ARMED > /dev/console
            exit 0
        fi
        n=$((n+1))
    done
    exit 1
) &
observer=$!
IFS= read -e -r -p 'tty> ' answer <&3 2>&4 || exit 1
wait "$observer"
case "$answer" in [a-z][a-z][A-Z][a-z]) ;; *) exit 1 ;; esac
printf 'FORM TTY EDIT %s\n' "$answer" > /dev/console
[ "$(/usr/bin/stty -g <&4)" = "$saved" ] || exit 1
printf '\033[3;1Hdrop\033[4D\033[K\033[1AOK %s\n' "$answer" >&4
echo FORM TTY RESTORED > /dev/console
echo FORM CONTROL DONE > /dev/console
'''
