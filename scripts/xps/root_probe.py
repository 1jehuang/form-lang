"""Direct-root byte-name and permission witness."""
import re

if __package__:
    from .linux_control import Mode
else:
    from linux_control import Mode


_ROOT = '/etc/验证'
_PATHS = (_ROOT, _ROOT + '/naïve', _ROOT + '/nai\u0308ve',
          _ROOT + '/' + '界' * 85, _ROOT + '/run')
_CSI = re.compile(rb'(?:\x1b\[|\x9b)[0-?]*[ -/]*[@-~]')


def _valid(value):
    return type(value) is bytes and re.fullmatch(rb'[0-9a-f]{32}', value) is not None


def install(tree, challenge: bytes) -> bytes:
    if not _valid(challenge):
        raise ValueError('expected 32 lowercase hex bytes')
    if any(p == _ROOT or p.startswith(_ROOT + '/') for p in tree) or (
            '/etc' in tree and tree['/etc'] is not None and
            not (isinstance(tree['/etc'], Mode) and tree['/etc'].data is None)):
        raise ValueError('reserved probe path conflict')
    directory, first, second, boundary, run = _PATHS
    tree.update({
        directory: Mode(None, 0o700),
        first: Mode(b'A/' + challenge + b'\n', 0o600),
        second: Mode(b'B/' + challenge + b'\n', 0o400),
        boundary: Mode(b'boundary\n', 0o440),
        run: Mode(b'#!/bin/sh\nexit 0\n', 0o550),
    })
    lines = []
    for path, tag in ((first, 'A'), (second, 'B')):
        lines.extend([
            '{',
            '    IFS= read -r value || exit 1',
            f'    [ "$value" = "{tag}/$marker" ] || exit 1',
            '    if IFS= read -r extra || [ -n "$extra" ]; then exit 1; fi',
            f"}} < '{path}' || exit 1",
        ])
    # Static paths only. Query all five in one installed stat invocation.
    paths = ' '.join(f"'{path}'" for path in _PATHS)
    lines.extend([
        f"IFS= read -r value < '{boundary}' || exit 1",
        '[ "$value" = boundary ] || exit 1',
        f"perm=$(/usr/bin/stat -c '%a' -- {paths}) || exit 1",
        '''[ "$perm" = '700
600
400
440
550' ] || exit 1''',
    ])
    lines.extend([
        f"'{run}' || exit 1",
        # PID 1 may still be repainting a start-job line. Delimit our own
        # record rather than accepting a marker buried in arbitrary output.
        "printf '\\nFORM FILES %s 700:600:400:440:550\\n' \"$marker\" > /dev/console || exit 1",
    ])
    return ('\n'.join(lines) + '\n').encode()


def check(data: bytes, challenge: bytes) -> bool:
    if not _valid(challenge):
        return False
    receipt = b'FORM FILES ' + challenge + b' 700:600:400:440:550'
    hit = re.search(rb'(?m)^' + receipt + rb'\r?\n', data)
    if not hit or _CSI.sub(b'', data).count(b'FORM FILES') != 1:
        return False
    return (b'Reached target Form control target.' in _CSI.sub(b'', data[:hit.start()])
            and data.find(b'FORM LIVE ') >= hit.end())
