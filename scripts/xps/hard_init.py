"""Inert guest script, archive identities and paired receipt protocol."""
from functools import partial
import os
import re

GROUPS = (('/boot-entry', '/init'), ('/a', '/b', '/c'), ('/empty1', '/empty2'))

INIT = br'''#!/bin/sh
set -eu
meta() {
    actual=$(/usr/bin/stat -c '%h:%s' "$1")
    [ "$actual" = "$2" ]
}
contents() {
    actual=$(/usr/bin/cat "$1")
    [ "$actual" = "$2" ]
}
[ /boot-entry -ef /init ]
for path in /boot-entry /init; do
    count=$(/usr/bin/stat -c %h "$path")
    [ "$count" = 2 ]
done
printf 'HARD entry=2\n'
[ /empty1 -ef /empty2 ]
meta /empty1 2:0
meta /empty2 2:0
printf 'HARD empty=2\n'
[ /a -ef /b ]
[ /a -ef /c ]
[ ! /a -ef /copy ]
for path in /a /b /c; do
    meta "$path" 3:32
    contents "$path" @TOKEN@
done
meta /copy 1:32
contents /copy @TOKEN@
printf 'HARD initial=3\n'
exec 3</a
printf 'changed:%s' @TOKEN@ > /b
for path in /a /b /c; do
    meta "$path" 3:40
    contents "$path" changed:@TOKEN@
done
printf 'HARD shared=3\n'
/usr/bin/rm /a
[ ! -e /a ]
meta /b 2:40
meta /c 2:40
printf 'HARD remaining=2\n'
/usr/bin/rm /b
[ ! -e /b ]
meta /c 1:40
contents /c changed:@TOKEN@
printf 'HARD last=1\n'
/usr/bin/rm /c
[ ! -e /c ]
meta /copy 1:32
contents /copy @TOKEN@
printf 'HARD independent=1\n'
held=$(/usr/bin/cat <&3)
exec 3<&-
printf 'HARD held=%s\n' "$held"
printf 'FORM CONTROL DONE\n'
/usr/bin/sleep 1
'''


def _token(value):
    if not isinstance(value, str) or not re.fullmatch('[0-9a-f]{32}', value):
        raise ValueError('invalid hardlinks challenge')
    return value.encode('ascii')


def case(arch):
    challenge = os.urandom(16).hex()
    token = _token(challenge)
    files = {'/copy': token}
    for paths, payload in zip(GROUPS, (INIT.replace(b'@TOKEN@', token), token, b'')):
        files.update(dict.fromkeys(paths, payload))
    if files.keys() & arch.keys():
        raise ValueError('hardlinks fixture path collision')
    return {**arch, **files}, partial(receipt, challenge=challenge)


def receipt(data, *, challenge):
    held = 'changed:' + _token(challenge).decode('ascii')
    expected = dict(entry=2, empty=2, initial=3, shared=3, remaining=2, last=1,
                    independent=1, held=held)
    if not isinstance(data, bytes):
        raise ValueError('invalid hardlinks transcript')
    # Count even styled or embedded duplicates, but accept only literal rows.
    clean = re.sub(rb'\x1b\[[0-?]*[ -/]*[@-~]', b'', data).replace(b'\r', b'')
    done = b'FORM CONTROL DONE'
    if any(text.count(done) != 1 or text.count(b'HARD ') > len(expected)
           for text in (data, clean)):
        raise ValueError('missing completion or ambiguous hardlinks transcript')
    before, marker, after = data.replace(b'\r\n', b'\n').partition(done + b'\n')
    if not marker or not before.endswith(b'\n') or b'HARD ' in after:
        raise ValueError('invalid hardlinks completion')
    rows = [line for line in before.split(b'\n') if b'HARD ' in line]
    for index, (key, value) in enumerate(expected.items()):
        if rows[index:index+1] != [f'HARD {key}={value}'.encode('ascii')]:
            raise ValueError(f'missing or incorrect hardlinks measurement: {key}')
    return expected
