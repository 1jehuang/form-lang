"""Offline receipt for one already-selected FORMV1 body, not bank integrity."""

import re
import struct

_HEADER = struct.Struct("<7Q")


def check(body: bytes, expected: dict[bytes, bytes]) -> None:
    """Require exactly the expected regular files, independent of row order."""
    if not isinstance(body, bytes) or not isinstance(expected, dict):
        raise ValueError("expected bytes and a file map")
    if not 64 <= len(body) <= 4 * 1024 * 1024 or not body.startswith(b"FORMV1\0\0"):
        raise ValueError("invalid snapshot size or magic")
    for path, data in expected.items():
        if (not isinstance(path, bytes) or not isinstance(data, bytes)
                or not re.fullmatch(rb"/persist/[A-Za-z0-9._-]+", path)
                or path in (b"/persist/.", b"/persist/..")):
            raise ValueError("invalid expected file")

    seen = set()
    pos = 8
    while True:
        if len(body) - pos < _HEADER.size:
            raise ValueError("missing or short row header")
        fields = _HEADER.unpack_from(body, pos)
        pos += _HEADER.size
        n, mode, size, _, at_ns, _, mt_ns = fields
        if not n:
            if any(fields) or pos != len(body):
                raise ValueError("invalid footer or trailing bytes")
            if len(seen) != len(expected):
                raise ValueError("missing files")
            return
        if mode != 0o100644 or max(at_ns, mt_ns) >= 1_000_000_000:
            raise ValueError("invalid mode or timestamp")
        available = len(body) - pos - _HEADER.size  # reserve footer
        if n >= 4096 or n > available or size > available - n:
            raise ValueError("invalid row length")
        path = body[pos:pos + n]
        pos += n
        if path not in expected or path in seen:
            raise ValueError("unexpected or duplicate file")
        if body[pos:pos + size] != expected[path]:
            raise ValueError("wrong file contents")
        seen.add(path)
        pos += size
