"""Positive full-size direct-root workload on one disposable Linux filesystem."""
from hashlib import sha256
import re
import secrets

if __package__:
    from . import arch_userspace, linux_control, root_media
else:
    import arch_userspace
    import linux_control
    import root_media


# The Linux oracle orders directories first, then leaves by raw path bytes.
# Probe both sides of the old limit, and the last two names of the new one.
ORDINALS = (4095, 4096, 4097, 8191, 8192)
_READ = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
rows=$(sha256sum @FILES@)
printf 'FORM CATALOG\n%s\nFORM CONTROL DONE\n' "$rows"
while :; do sleep 60; done
'''


def _fill(tools, token):
    files = dict(tools)
    files.update({'/sbin/init': _READ, '/lib': linux_control.Link('usr/lib'),
                  '/dev': None, '/proc': None, '/sys': None, '/run': None, '/tmp': None})
    # Include implicit parents. Use many small directories, not one enormous
    # directory item, and never interpolate any of the utility paths in shell.
    dirs = {p for p, v in files.items() if v is None}
    for name in files:
        parts = name.split('/')
        dirs.update('/'.join(parts[:i]) for i in range(2, len(parts)))
    leaves = set(files) - dirs
    if any(p >= '/zz-catalog' for p in dirs | leaves):
        raise ValueError('overlapping capacity fixture')
    n = 8192 - len(dirs) - len(leaves) - 129  # parent plus 128 shards
    if not 4098 <= n <= 8192:
        raise ValueError('unexpected utility footprint')
    names = []
    for i in range(n):
        name = f'/zz-catalog/{i % 128:03d}/cell-{i // 128:02d}'
        names.append(name)
        files[name] = b'cell:' + sha256(token + name.encode()).digest()
    names.sort()
    selected = tuple(names[order - 8192 + n - 1] for order in ORDINALS)
    files['/sbin/init'] = _READ.replace(b'@FILES@', ' '.join(selected).encode())
    return files, selected


def receipt(output, files, selected):
    expected = b''.join(f'{sha256(files[name]).hexdigest()}  {name}\n'.encode()
                        for name in selected)
    head, marker, rest = output.replace(b'\r\n', b'\n').partition(b'FORM CATALOG\n')
    if (not marker or head and not head.endswith(b'\n')
            or b'FORM CATALOG' in head or b'FORM CONTROL' in head
            or re.search(rb'[0-9a-fA-F]{64}[ \t]+\*?/zz-catalog/', head)
            or rest != expected + b'FORM CONTROL DONE\n'):
        raise ValueError('unexpected catalog receipt')


def create(work):
    files, selected = _fill(arch_userspace.sparse_files(), secrets.token_bytes(32))
    # mkfs can grow the compact 256 MiB image when reserving metadata for
    # this many inodes. Use the existing system geometry and sparse digest.
    return root_media.prepare_system(work, files), files, selected
