"""Fixed 8251-zero two-commit DELETE/EXTRA receipt, not SQL integrity_check."""

import struct

if __package__:
    from . import persist_rows
else:
    import persist_rows

_DB = b'/persist/settings.db'
_LOG = _DB + b'-journal'


def check(previous: bytes, newest: bytes) -> bytes:
    """Check selected FORMV1 bodies and return the exact saved database."""
    start = 8 + 56 + len(_DB)
    end = start + 24576
    journal = end + 56 + len(_LOG)
    if (not isinstance(previous, bytes) or not isinstance(newest, bytes)
            or len(newest) != end + 56 or len(previous) != journal + 16928 + 56):
        raise ValueError('wrong snapshot size or type')
    db = newest[start:end]
    log = previous[journal:-56]
    persist_rows.check(newest, {_DB: db})
    persist_rows.check(previous, {_DB: db, _LOG: log})
    # The row checker accepts permutations. Only the DB has this name length.
    if previous[8:16] != len(_DB).to_bytes(8, 'little'):
        raise ValueError('database must precede journal')
    return check_pages(db, log)


def check_pages(db: bytes, log: bytes) -> bytes:
    """Check the same database and rollback journal across storage formats."""
    if type(db) is not bytes or type(log) is not bytes or len(db) != 24576 or len(log) != 16928:
        raise ValueError('wrong database or rollback length')
    if (db[:16] != b'SQLite format 3\0'
            or db[16:24] != bytes([16, 0, 1, 1, 0, 64, 32, 32])
            or db[24:32] != struct.pack('>II', 2, 6)
            or db[44:48] != struct.pack('>I', 4)
            or db[56:60] != struct.pack('>I', 1)
            or db[72:96] != bytes(20) + struct.pack('>I', 2)):
        raise ValueError('unexpected database header')
    magic, count, nonce, pages, sector, size = struct.unpack_from('>8s5I', log)
    if (magic != bytes.fromhex('d9d505f920a163d7') or count != 4 or pages != 4
            or sector != 512 or size != 4096 or any(log[28:512])):
        raise ValueError('unexpected rollback header')
    pos = sector
    for expected in range(1, 5):
        number, page, checksum = struct.unpack_from('>I4096sI', log, pos)
        if number != expected:
            raise ValueError('unexpected rollback page order')
        if checksum != (nonce + sum(page[3896:0:-200])) & 0xffffffff:
            raise ValueError('wrong rollback sample checksum')
        pos += size + 8
    return db
