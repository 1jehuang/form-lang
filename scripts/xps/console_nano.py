"""Guest-only GNU nano: save an edited challenge with Ctrl-X, never a command."""
if __package__:
    from . import console_edit, console_line
else:
    import console_edit
    import console_line


class Prompt(console_edit.Prompt):
    record = b'FORM TTY WROTE '

    def events(self):
        # Same deliberate typo, cursor motion and repair as Readline. No
        # Return here: the editor writes the trailing newline itself.
        def key(k, down):
            return dict(type='key', data=dict(down=down, key=dict(type='qcode', data=k)))

        return super().events()[:-2] + [key('ctrl', True), key('x', True),
                                        key('x', False), key('ctrl', False)]


# Fixed bytes executed only in the disposable systemd guest. No host config,
# input, shell command typed at the prompt, or answer supplied in the root.
COMMAND = console_line.OPEN + br'''export TERM=linux LC_ALL=C HOME=/tmp
saved=$(/usr/bin/stty -g <&3)
(
    n=0
    while [ "$n" -lt 40 ]; do
        state=$(/usr/bin/stty -g <&4)
        if [ "$state" != "$saved" ]; then
            IFS=: read -r flags out ctl local rest <<EOF
$state
EOF
            if [ $((0x$local & 10)) -eq 0 ] && [ $((0x$flags & 256)) -eq 0 ] &&
               [ $((0x$out & 4)) -eq 0 ]; then
                echo FORM TTY ARMED > /dev/console
                exit 0
            fi
        fi
        n=$((n+1))
    done
    exit 1
) &
observer=$!
/usr/bin/nano --ignorercfiles --restricted --saveonexit /tmp/note <&3 >&4
wait "$observer"
# Reject a NUL, extra byte, missing newline or short write. Read the file,
# not the screen, which might show text from a still-dirty buffer.
if IFS= read -r -d '' -n 6 record < /tmp/note; then exit 1; fi
case "$record" in [a-z][a-z][A-Z][a-z]'
') ;; *) exit 1 ;; esac
answer=${record%?}
printf 'FORM TTY WROTE %s\n' "$answer" > /dev/console
[ "$(/usr/bin/stty -g <&4)" = "$saved" ] || exit 1
# Exercise bare LF from column four independently of the editor's own
# repaint choices. Incorrect ONLCR would lose the first three letters.
/usr/bin/stty -onlcr <&3
printf '\033[2J\033[Htty> %s\033[4G\n%s\rOK ' "$answer" "$answer" >&4
/usr/bin/stty "$saved" <&3
[ "$(/usr/bin/stty -g <&4)" = "$saved" ] || exit 1
echo FORM TTY RESTORED > /dev/console
echo FORM CONTROL DONE > /dev/console
'''
