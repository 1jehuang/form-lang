"""Static persistence probe and supplementary console receipt for compare.live_service."""
import re

_STAMP = b"IFS=' ' read -r before idle_time < /proc/uptime || exit 1\n"
_TOKEN = b'/persist/token'
_CHALLENGE = b'/etc/persist-challenge'


def _marker(writing):
    if type(writing) is not bool:
        raise ValueError('invalid persistence direction')
    return b'FORM STORE SAVED' if writing else b'FORM STORE FOUND'


def script(before: bytes, writing: bool) -> bytes:
    marker = _marker(writing)
    if (before.count(_STAMP) != 1 or b'\n' + _STAMP not in before or
            b'FORM STORE' in before):
        raise ValueError('expected unmodified live service stamp')
    absent, source = (_TOKEN, _CHALLENGE) if writing else (_CHALLENGE, _TOKEN)
    probe = br'''[ ! -e %s ] && [ ! -L %s ] || exit 1
{
    IFS= read -r store_token || exit 1
    if IFS= read -r store_extra || [ -n "$store_extra" ]; then exit 1; fi
} < %s || exit 1
[ "${#store_token}" = 32 ] || exit 1
case "$store_token" in *[!0123456789abcdef]*) exit 1 ;; esac
''' % (absent, absent, source)
    if writing:
        probe += br'''umask 022
printf '%s\n' "$store_token" > /persist/token || exit 1
/usr/bin/sync /persist/token || exit 1
'''
    probe += b"printf '" + marker + br''' %s\n' "$store_token" > /dev/console || exit 1
'''
    return before.replace(_STAMP, probe + _STAMP)


def check(data: bytes, token: str, writing: bool) -> None:
    """Caller also checks the original, unchanged trace with compare.live_service."""
    if (not isinstance(data, bytes) or not isinstance(token, str) or
            not re.fullmatch('[0-9a-f]{32}', token)):
        raise ValueError('invalid persistence receipt input')
    line = _marker(writing) + b' ' + token.encode('ascii')
    clean = re.sub(rb'\x1b\[[0-?]*[ -/]*[@-~]', b'', data).replace(b'\r', b'')
    if (not re.search(rb'(?m)^' + line + rb'\r?\n', data) or
            clean.count(b'FORM STORE') != 1 or
            not 0 <= clean.find(b'Reached target Form control target.') < clean.find(line)
            < clean.find(b'FORM LIVE') < clean.find(b'FORM CONTROL DONE')):
        raise ValueError('missing, repeated or misplaced persistence receipt')
