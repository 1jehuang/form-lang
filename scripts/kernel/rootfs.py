"""Convert a trusted Linux rootfs tarball to Form's immutable newc input.

Supply a SHA-256 obtained from a verified release. No download, execution,
host extraction or filesystem traversal through archive links. This is a
development tool, not a sandbox for untrusted images.
"""
import argparse
import gzip
import hashlib
import io
import lzma
import os
from pathlib import Path
import re
import stat
import tarfile
import tempfile


LIMIT = 768 << 20
# Some flat exports include these conventional mount-time aliases. Never
# import them over the kernel's synthetic /dev or accept arbitrary targets.
DEV_ALIASES = {'dev/fd': '/proc/self/fd', 'dev/stdin': 'fd/0',
               'dev/stdout': 'fd/1', 'dev/stderr': 'fd/2'}


def relative(name, root=''):
    if root:
        if name == root:
            return ''
        if not name.startswith(root + '/'):
            raise ValueError(name)
        path = name[len(root) + 1:]
    else:
        if name == '.':
            return ''
        path = name.removeprefix('./')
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


def index(archive, *, root='', metadata=(), limit=LIMIT):
    entries = {}
    seen = set()
    names = 0
    for item in archive:
        if len(seen) >= 65536 or not 0 <= item.size <= limit:
            raise ValueError(item.name)
        if item.name in metadata:
            if (item.name in seen or item.type != tarfile.REGTYPE or item.mode & 0o111
                    or item.sparse is not None):
                raise ValueError(item.name)
            seen.add(item.name)
            continue
        path = relative(item.name, root)
        # Check canonical names before excluding even the synthetic directories.
        key = (root, path)
        names += len(path.encode()) + 1
        if (key in seen or names > 16 << 20 or item.type not in
                (tarfile.DIRTYPE, tarfile.REGTYPE, tarfile.SYMTYPE, tarfile.LNKTYPE)
                or item.sparse is not None or (not item.isfile() and item.size)):
            raise ValueError(item.name)
        seen.add(key)
        if path.split('/')[0] in ('proc', 'dev'):
            if not root and ((path == 'dev/pts' and item.isdir()) or
                             (item.issym() and DEV_ALIASES.get(path) == item.linkname)):
                continue
            if path not in ('proc', 'dev') or not item.isdir():
                raise ValueError(item.name)
            continue
        entries[path] = item
    # A flat export may omit '.', but a named bootstrap must contain its root.
    if root or '' in entries:
        if '' not in entries or not entries.pop('').isdir():
            raise ValueError('missing bootstrap root')
    if not entries:
        raise ValueError('empty rootfs')
    for path in entries:
        parent = path.rpartition('/')[0]
        if parent and (parent not in entries or not entries[parent].isdir()):
            raise ValueError(path)
    return entries


def record(out, ino, path, mode, uid, gid, data, *, limit=LIMIT):
    name = path.encode() + b'\0'
    fields = (ino, mode, uid, gid, 1, 0, len(data), 0, 0, 0, 0, len(name), 0)
    if any(not 0 <= n <= 0xffffffff for n in fields):
        raise ValueError(path)
    header = b'070701' + b''.join(f'{n:08X}'.encode() for n in fields) + name
    if out.tell() + len(header) + len(data) + 6 > limit:
        raise ValueError('newc too large')
    out.write(header + bytes(-len(header) % 4))
    out.write(data)
    out.write(bytes(-len(data) % 4))


def write_image(archive, out, *, root='', metadata=(), limit=LIMIT):
    entries = index(archive, root=root, metadata=metadata, limit=limit)
    for ino, path in enumerate(sorted(entries), 1):
        item = entries[path]
        if item.islnk():
            # The hosted newc ABI requires nlink=1. Copy only regular targets.
            item = entries.get(relative(item.linkname, root))
            if item is None or not item.isfile():
                raise ValueError(path)
        if item.isdir():
            kind, data = stat.S_IFDIR, b''
        elif item.issym():
            kind, data = stat.S_IFLNK, link_bytes(path, item.linkname)
        else:
            if out.tell() + item.size > limit:
                raise ValueError(path)
            with archive.extractfile(item) as stream:
                kind, data = stat.S_IFREG, stream.read()
            if len(data) != item.size:
                raise ValueError(path)
        record(out, ino, path, kind | (item.mode & 0o7777), item.uid, item.gid, data, limit=limit)
    record(out, 0, 'TRAILER!!!', 0, 0, 0, b'', limit=limit)
    return len(entries)


def decompress(blob):
    stream = io.BytesIO(blob)
    if blob.startswith(b'\x1f\x8b'):
        return gzip.open(stream)
    if blob.startswith(b'\xfd7zXZ\0'):
        return lzma.open(stream)
    if blob.startswith(b'\x28\xb5\x2f\xfd'):
        from compression import zstd
        return zstd.open(stream)
    return stream


def convert(source, image, sha256, *, size=None, root='', metadata=(), limit=LIMIT):
    if not re.fullmatch('[a-f0-9]{64}', sha256):
        raise ValueError('expected lowercase SHA256')
    st = source.stat()
    if (not stat.S_ISREG(st.st_mode) or not 0 < st.st_size <= limit or
            size is not None and st.st_size != size):
        raise ValueError('wrong bootstrap size')
    with source.open('rb') as stream:
        blob = stream.read(st.st_size + 1)
    if len(blob) != st.st_size or hashlib.sha256(blob).hexdigest() != sha256:
        raise ValueError('wrong bootstrap SHA256')
    # Check the compressed bytes once and parse that same snapshot. Bound
    # both tar expansion and the final newc, including duplicated hard links.
    with tempfile.TemporaryFile(dir=image.parent) as raw:
        with decompress(blob) as compressed:
            while chunk := compressed.read(1 << 20):
                if raw.tell() + len(chunk) > limit:
                    raise ValueError('tar too large')
                raw.write(chunk)
        raw.seek(0)
        with tarfile.open(fileobj=raw, mode='r:') as archive:
            with tempfile.NamedTemporaryFile(dir=image.parent) as out:
                count = write_image(archive, out, root=root, metadata=metadata, limit=limit)
                out.flush()
                os.fchmod(out.fileno(), 0o400)
                os.link(out.name, image)  # publish complete output, never overwrite
                return count, out.tell()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sha256', required=True, help='trusted archive digest')
    parser.add_argument('source', type=Path)
    parser.add_argument('image', type=Path)
    args = parser.parse_args()
    try:
        count, size = convert(args.source, args.image, args.sha256)
    except (ValueError, OSError, tarfile.TarError, EOFError, lzma.LZMAError) as exc:
        parser.error(str(exc))
    print(f'{count} entries, {size} bytes')
