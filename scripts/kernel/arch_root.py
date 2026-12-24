"""Offline Arch Linux bootstrap -> Form kernel newc (Python 3.14+).

Obtain archlinux-bootstrap-x86_64.tar.zst and .sig from the official
geo.mirror.pkgbuild.com/iso/2026.12.01/ release over HTTPS. Check sha256sums.txt
and verify with gpgv --keyring /absolute/path/to/dearmored-archlinux.gpg FILE.sig FILE
using a trusted Arch keyring and checking the release signing fingerprint
3E80CA1A8B89F69CBA57D98A76A5EF9054449A5C. The converter pins those exact bytes.

python3 arch_root.py archlinux-bootstrap-x86_64.tar.zst /absolute/path/arch.cpio
Pass the image to --initramfs and ['/bin/bash', '-c', CHECK] after --.
Require status 0 and OUTPUT between the kernel banner and exit line.
Never run the payload or CHECK on the host. No extraction, overlay or host ELF.
Only file contents, symlink targets and basic metadata are represented. Hard
links become independent files (kernel requires nlink=1), not shared inodes.
"""
import argparse
import hashlib
import io
import os
from pathlib import Path
import stat
import tarfile
import tempfile

ROOT = 'root.x86_64'
SIZE = 127777964
SHA256 = '9aae9261f3cbbbec396f73ca0173834f0f451e33679ad753f1a80a0dec7eeb0c'
IMAGE_SHA256 = '38950ce4b701049a8ef04db06e377b150d73fd8c6ffd25acc18daa10d214c2fa'
LIMIT = 768 << 20
CHECK = r'''set -eu -o pipefail
export LC_ALL=C PATH=/usr/bin
. /etc/os-release
[ "$ID" = arch ]
[ -x /lib64/ld-linux-x86-64.so.2 ]
/usr/bin/env -i LC_ALL=C /bin/sh -ec '/usr/bin/cat /etc/os-release' | /usr/bin/grep -x 'ID=arch'
printf 'arch userspace ok\n'
'''
OUTPUT = b'ID=arch\narch userspace ok\n'


def relative(name):
    if name == ROOT:
        return ''
    prefix = ROOT + '/'
    if not name.startswith(prefix):
        raise ValueError(name)
    path = name[len(prefix):]
    if (len(path.encode()) > 4094 or '\0' in path or path == 'TRAILER!!!' or
            any(p in ('', '.', '..') or len(p.encode()) > 255 for p in path.split('/'))):
        raise ValueError(name)
    return path


def link_bytes(path, target):
    # Absolute links are guest-rooted. Never resolve against the host.
    data = target.encode()
    if not data or len(data) > 4095 or b'\0' in data:
        raise ValueError(path)
    depth = 0 if target.startswith('/') else path.count('/')
    for part in target.split('/'):
        if part not in ('', '.'):
            depth += -1 if part == '..' else 1
            if depth < 0 or len(part.encode()) > 255:
                raise ValueError(path)
    return data


def index(archive):
    entries = {}
    seen = set()
    for item in archive:
        if item.name in seen or len(seen) >= 65536 or not 0 <= item.size <= LIMIT:
            raise ValueError(item.name)
        seen.add(item.name)
        if item.name in ('version', 'pkglist.x86_64.txt'):
            if item.type != tarfile.REGTYPE or item.mode & 0o111:
                raise ValueError(item.name)
            continue
        path = relative(item.name)
        if (item.type not in (tarfile.DIRTYPE, tarfile.REGTYPE, tarfile.SYMTYPE, tarfile.LNKTYPE)
                or item.sparse is not None or (not item.isfile() and item.size)):
            raise ValueError(item.name)
        if path.split('/')[0] in ('proc', 'dev'):
            if path not in ('proc', 'dev') or not item.isdir():
                raise ValueError(item.name)
            continue
        entries[path] = item
    if '' not in entries or not entries.pop('').isdir():
        raise ValueError('missing bootstrap root')
    for path in entries:
        parent = path.rpartition('/')[0]
        if parent and (parent not in entries or not entries[parent].isdir()):
            raise ValueError(path)
    return entries


def record(out, ino, path, mode, uid, gid, data):
    name = path.encode() + b'\0'
    fields = (ino, mode, uid, gid, 1, 0, len(data), 0, 0, 0, 0, len(name), 0)
    if any(not 0 <= n <= 0xffffffff for n in fields):
        raise ValueError(path)
    header = b'070701' + b''.join(f'{n:08X}'.encode() for n in fields) + name
    if out.tell() + len(header) + len(data) + 6 > LIMIT:
        raise ValueError('newc too large')
    out.write(header + bytes(-len(header) % 4))
    out.write(data)
    out.write(bytes(-len(data) % 4))


def write_image(archive, out):
    entries = index(archive)
    for ino, path in enumerate(sorted(entries), 1):
        item = entries[path]
        if item.islnk():
            item = entries.get(relative(item.linkname))
            if item is None or not item.isfile():
                raise ValueError(path)
        if item.isdir():
            kind, data = stat.S_IFDIR, b''
        elif item.issym():
            kind, data = stat.S_IFLNK, link_bytes(path, item.linkname)
        else:
            if out.tell() + item.size > LIMIT:
                raise ValueError(path)
            with archive.extractfile(item) as stream:
                kind, data = stat.S_IFREG, stream.read()
        record(out, ino, path, kind | (item.mode & 0o7777), item.uid, item.gid, data)
    record(out, 0, 'TRAILER!!!', 0, 0, 0, b'')
    return len(entries)


def convert(source, image):
    if not source.is_file() or source.stat().st_size != SIZE:
        raise ValueError('wrong bootstrap size')
    with source.open('rb') as stream:
        blob = stream.read(SIZE + 1)
    if len(blob) != SIZE or hashlib.sha256(blob).hexdigest() != SHA256:
        raise ValueError('wrong bootstrap SHA256')
    from compression import zstd
    with tempfile.TemporaryFile(dir=image.parent) as raw:
        with zstd.open(io.BytesIO(blob)) as compressed:
            while chunk := compressed.read(1 << 20):
                if raw.tell() + len(chunk) > LIMIT:
                    raise ValueError('tar too large')
                raw.write(chunk)
        raw.seek(0)
        with tarfile.open(fileobj=raw, mode='r:') as archive:
            with tempfile.NamedTemporaryFile(dir=image.parent) as out:
                count = write_image(archive, out)
                out.flush()
                os.fchmod(out.fileno(), 0o400)
                os.link(out.name, image)  # publish complete output, never overwrite
                return count, out.tell()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('image', type=Path)
    args = parser.parse_args()
    count, size = convert(args.source, args.image)
    print(f'{count} entries, {size} bytes')
