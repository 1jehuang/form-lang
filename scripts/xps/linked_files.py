"""One private Btrfs image, with packed and cross-directory hard links made by Linux."""
from dataclasses import replace
from hashlib import file_digest, sha256
import os
import re
import secrets

if __package__:
    from . import arch_userspace, chunk_linux, linux_control, root_media
else:
    import arch_userspace
    import chunk_linux
    import linux_control
    import root_media


# The group's source need not sort first: even the executable chosen by
# the kernel has a zero-length continuation in the resulting newc stream.
GROUPS = (('/base/source', '/base/again', '/other/borrowed'),
          ('/sbin/init', '/sbin/first'), ('/plain', '/other/empty'))
_NAME = '\xe9\u20ac\U0001f331'
_WRITE = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
mount -n -t proc proc /proc
mount -n -t sysfs sysfs /sys
mount -n -t devtmpfs devtmpfs /dev
test -b /dev/vda
mount -n -t btrfs -o noatime,nodiscard,subvol=@ /dev/vda /mnt
cd /mnt
ln base/source base/again
ln base/source other/borrowed
ln sbin/init sbin/first
ln plain other/empty
name=$(printf '\303\251\342\202\254\360\237\214\261')
/usr/bin/ln -s "../base/$name" other/utf8
test -L other/utf8
test other/utf8 -ef "base/$name"
counts=$(stat -c '%h:%a:%n' base/source base/again other/borrowed sbin/init plain)
cd /
umount -n /mnt
printf '\nFORM LINKED\n%s\nFORM CONTROL DONE\n' "$counts"
while :; do sleep 60; done
'''
_READ = br'''#!/bin/sh
set -eu
export PATH=/usr/bin
test /sbin/first -ef /sbin/init
test /base/source -ef /base/again
test /other/borrowed -ef /base/again
test ! /base/source -ef /distinct
test /plain -ef /other/empty
test ! -s /other/empty
name=$(printf '\303\251\342\202\254\360\237\214\261')
test -L /other/utf8
test /other/utf8 -ef "/base/$name"
counts=$(stat -c '%h:%a' /other/borrowed /base/again /distinct /sbin/first /other/empty)
rows=$(sha256sum /base/source /base/again /other/borrowed /distinct /other/utf8)
printf '\nFORM ALIASES\n%s\n%s\nFORM CONTROL DONE\n' "$counts" "$rows"
while :; do sleep 60; done
'''


def _frame(data, label, body):
    out = data.replace(b'\r\n', b'\n')
    frame = label + b'\n' + body + b'FORM CONTROL DONE\n'
    if (out.count(label) != 1 or out.count(b'FORM CONTROL') != 1 or not out.endswith(frame)
            or len(out) > len(frame) and out[-len(frame)-1] != 10):
        raise ValueError('hard-link receipt')
    return out[:-len(frame)]


def receipt(data, content):
    digest = sha256(content).hexdigest().encode()
    rows = b''.join(digest + b'  ' + name.encode() + b'\n' for name in (*GROUPS[0], '/distinct'))
    rows += sha256(digest).hexdigest().encode() + b'  /other/utf8\n'
    prefix = _frame(data, b'FORM ALIASES', b'3:640\n3:640\n1:640\n2:755\n2:644\n' + rows)
    if re.search(rb'[0-9a-fA-F]{64}[ \t]+\*?/(?:base/|other/|distinct)', prefix):
        raise ValueError('duplicate hard-link evidence')


def create(parent):
    """Never open a caller-supplied image for writes. Use the bounded Linux writer only."""
    chunk_linux._private(parent)
    work = parent / 'links'
    work.mkdir(mode=0o700)
    directory = chunk_linux._private(work)
    content = sha256(secrets.token_bytes(32)).hexdigest().encode() * 1024
    value = linux_control.Mode(content, 0o640)
    files = arch_userspace.link_files()
    files.update({'/sbin/init': _READ, '/lib': linux_control.Link('usr/lib'), '/other': None,
                  '/dev': None, '/proc': None, '/sys': None, '/run': None, '/tmp': None,
                  '/base/source': value, '/distinct': value, '/plain': b''})
    if '/other/utf8' in files or '/base/' + _NAME in files:
        raise ValueError('pre-existing guest link')
    files['/base/' + _NAME] = linux_control.Mode(sha256(content).hexdigest().encode(), 0o640)
    tree = root_media.prepare(work, files)
    for source, *names in GROUPS:
        for name in names:
            if name in files:
                raise ValueError('pre-existing hard link')
            files[name] = files[source]
    expected = root_media.expected(files, groups=GROUPS,
                                   guest_links=(('/other/utf8', '../base/' + _NAME),))
    image = work / 'root.btrfs'
    if tree.partition != image or tree.length != 256 << 20:
        raise ValueError('unexpected link root')
    tools = arch_userspace.link_tools()
    tools.update({'/lib': linux_control.Link('usr/lib'), '/init': _WRITE,
                  '/proc': None, '/sys': None, '/mnt': None, '/tmp': None, '/run': None})
    with (work / 'init').open('xb') as fh:
        fh.write(linux_control.newc(tools))
    before = chunk_linux._check(image, tree.length, 96)
    with image.open('rb') as src:
        def stable():
            if (not os.path.samestat(directory, chunk_linux._private(work))
                    or not os.path.samestat(before, os.fstat(src.fileno()))
                    or not os.path.samestat(before, chunk_linux._check(image, tree.length, 128))):
                raise ValueError('replaced test root')
        stable()
        report = chunk_linux._populate(work)
        stable()
        _frame(report, b'FORM LINKED', b'3:640:base/source\n3:640:base/again\n3:640:other/borrowed\n'
               b'2:755:sbin/init\n2:644:plain\n')
        digest = file_digest(src, 'sha256').hexdigest()
        stable()
    if tree.digest == digest:
        raise ValueError('unchanged link root')
    return replace(tree, digest=digest, archive=expected), content
