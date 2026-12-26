"""Static editor insertion and supplementary station receipts."""
import re

if __package__:
    from . import compare, console_edit, console_nano, persist_service
else:
    import compare
    import console_edit
    import console_nano
    import persist_service

_DONE = b'echo FORM CONTROL DONE > /dev/console\n'
_TARGET = b'Reached target Form control target.'
_SAVE = br'''[ ! -e /persist/input ] && [ ! -L /persist/input ] || exit 1
umask 022
printf '%s %s\n' "$marker" "$answer" > /persist/input || exit 1
/usr/bin/sync /persist/input || exit 1
printf 'FORM DESK SAVED %s %s\n' "$marker" "$answer" > /dev/console || exit 1
'''
# Bash read: reject NUL or a 39th byte, retain the final LF at EOF.
_FIND = br'''[ -f /persist/input ] && [ ! -L /persist/input ] || exit 1
if IFS= read -r -d '' -n 39 record < /persist/input; then exit 1; fi
[ "${#record}" = 38 ] || exit 1
old=${record%% *}
[ "${#old}" = 32 ] || exit 1
case "$old" in *[!0-9a-f]*) exit 1 ;; esac
case "${record#* }" in [a-z][a-z][A-Z][a-z]'
') ;; *) exit 1 ;; esac
printf 'FORM DESK FOUND %s' "$record" > /dev/console || exit 1
'''

# Stage the service's marker first. Require nano itself to publish both
# files. A later sync would hide a missing editor flush or publish twice.
_STAGE = br'''[ ! -e /persist/input ] && [ ! -L /persist/input ] || exit 1
[ ! -e /persist/note ] && [ ! -L /persist/note ] || exit 1
umask 022
printf '%s\n' "$marker" > /persist/input
'''
_SAVED = br'''[ -f /persist/note ] && [ ! -L /persist/note ] || exit 1
printf 'FORM DESK SAVED %s %s\n' "$marker" "$answer" > /dev/console
'''
_REOPEN = br'''[ -f /persist/input ] && [ ! -L /persist/input ] || exit 1
[ -f /persist/note ] && [ ! -L /persist/note ] || exit 1
if IFS= read -r -d '' -n 34 tag < /persist/input; then exit 1; fi
if IFS= read -r -d '' -n 6 note < /persist/note; then exit 1; fi
case "$tag" in *'
') ;; *) exit 1 ;; esac
old=${tag%?}
[ "${#old}" = 32 ] || exit 1
case "$old" in *[!0-9a-f]*) exit 1 ;; esac
case "$note" in [a-z][a-z][A-Z][a-z]'
') ;; *) exit 1 ;; esac
printf 'FORM DESK FOUND %s %s' "$old" "$note" > /dev/console
'''


def script(before: bytes, writing: bool, *, nano=False) -> bytes:
    stamp = persist_service._STAMP
    edit = console_edit.COMMAND
    setup, verify = b'', _SAVE if writing else _FIND
    if type(nano) is not bool:
        raise ValueError('invalid editor selector')
    if nano and writing:
        if console_nano.COMMAND.count(b'/tmp/note') != 2:
            raise ValueError('unexpected nano path')
        edit = console_nano.COMMAND.replace(b'/tmp/note', b'/persist/note')
        setup, verify = _STAGE, _SAVED
    elif nano:
        verify = _REOPEN
    if (type(writing) is not bool or not isinstance(before, bytes) or
            not before.startswith(b'#!/bin/sh\nset -eu\n') or not before.endswith(_DONE) or
            before.count(stamp) != 1 or b'\n' + stamp not in before or
            b'FORM DESK' in before or b'FORM TTY' in before or
            not edit.endswith(b'\n' + _DONE) or edit.count(b'FORM CONTROL') != 1):
        raise ValueError('unexpected station service template')
    # Standalone subshell: an OR-list would suppress errexit inside the edit.
    block = b'(\n' + setup + edit[:-len(_DONE)] + verify + b')\n'
    return before.replace(stamp, block + stamp)


def check(data: bytes, keys: console_edit.Prompt, token: bytes, writing: bool) -> None:
    """Caller also verifies compare.live_service and independent storage bytes."""
    if (type(writing) is not bool or not isinstance(data, bytes) or
            type(keys) not in (console_edit.Prompt, console_nano.Prompt) or not isinstance(token, bytes) or
            (type(keys) is console_nano.Prompt and not writing) or
            not re.fullmatch(rb'[0-9a-f]{32} [a-wyz]{2}[A-WYZ][a-wyz]\n', token) or
            len(set(token[33:37].lower())) != 4):
        raise ValueError('invalid station challenge or record')
    live = compare._LIVE.search(data)
    answer = keys.answer.encode('ascii')
    if not live or (writing and token != live[4] + b' ' + answer + b'\n'):
        raise ValueError('missing live service or inconsistent station write')
    desk = b'FORM DESK SAVED ' if writing else b'FORM DESK FOUND '
    clean = re.sub(rb'\x1b\[[0-?]*[ -/]*[@-~]', b'', data).replace(b'\r', b'')
    if (clean.count(_TARGET) != 1 or clean.count(b'FORM TTY') != 3 or
            any(clean.count(prefix) != 1 for prefix in (b'FORM DESK', b'FORM LIVE', b'FORM CONTROL'))):
        raise ValueError('ambiguous station trace')
    pos = clean.index(_TARGET) + len(_TARGET)
    label = b'FORM TTY WROTE ' if type(keys) is console_nano.Prompt else b'FORM TTY EDIT '
    for line in (b'FORM TTY ARMED', label + answer, b'FORM TTY RESTORED',
                 desk + token[:-1], live[0].splitlines()[0], b'FORM CONTROL DONE'):
        pos = clean.find(b'\n' + line + b'\n', pos)
        if pos < 0 or not re.search(rb'(?m)^' + re.escape(line) + rb'\r?\n', data):
            raise ValueError('missing or misplaced station receipt')
