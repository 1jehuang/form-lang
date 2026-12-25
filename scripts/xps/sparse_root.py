"""Canonical sparse identity for private synthetic root images.

SHA256 input: DOMAIN (including NUL), total byte size, then ascending
(offset, byte count, raw bytes) records for nonzero aligned MiB chunks.
All integers are unsigned big-endian 8 bytes. Only the tail can be short.
"""
import errno
import hashlib
import os
import stat
import struct

DOMAIN = b"Form/sparse-root/v1\0"
CHUNK = 1 << 20


def _info(fd):
    s = os.fstat(fd)
    if not stat.S_ISREG(s.st_mode) or s.st_nlink != 1:
        raise ValueError("expected single-link regular file")
    return s


def _snapshot(fd):
    s = _info(fd)
    if not 0 <= s.st_blocks * 512 < 512 * CHUNK:
        raise ValueError("root allocation exceeds sparse budget")
    return (s.st_dev, s.st_ino, s.st_size, s.st_mode, s.st_uid, s.st_gid,
            s.st_blocks, s.st_mtime_ns, s.st_ctime_ns)


def stream(src, length, *, dst=None, start=0) -> str:
    """Use fresh exclusive binary handles. Caller guarantees a zero destination
    range outside headers and discards partial output on any error. SEEK_DATA
    may advance the source descriptor position. No buffered I/O may be pending.
    """
    if type(length) is not int or length <= 0 or type(start) is not int or start < 0:
        raise ValueError("invalid root range")
    fd = src.fileno()
    before = _snapshot(fd)
    if before[2] != length:
        raise ValueError("wrong root size")
    if dst is not None:
        out = dst.fileno()
        target = _info(out)
        if (target.st_dev, target.st_ino) == before[:2]:
            raise ValueError("root aliases destination")
        if start + length + 33 * 512 > target.st_size:
            raise ValueError("insufficient space before backup GPT")

    digest = hashlib.sha256(DOMAIN + struct.pack(">Q", length))
    cursor = visited = 0
    while cursor < length:
        try:
            data = os.lseek(fd, cursor, os.SEEK_DATA)
        except OSError as exc:
            if exc.errno != errno.ENXIO:
                raise
            break
        if not cursor <= data < length:
            raise ValueError("invalid SEEK_DATA offset")
        visited += 1
        if visited > 1024:
            raise ValueError("too many reported data chunks")
        offset = data - data % CHUNK
        size = min(CHUNK, length - offset)
        block = os.pread(fd, size, offset)
        if len(block) != size:
            raise ValueError("short root read")
        if block.count(0) != size:
            digest.update(struct.pack(">QQ", offset, size))
            digest.update(block)
            if dst is not None and os.pwrite(out, block, start + offset) != size:
                raise ValueError("short root write")
        cursor = offset + size
    if _snapshot(fd) != before:
        raise ValueError("root changed while streaming")
    return digest.hexdigest()
