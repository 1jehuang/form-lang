"""One journaled application, one private disposable namespace, no host database."""
from hashlib import sha256
import re
import secrets

if __package__:
    from . import arch_userspace, compare, cow_linux, linux_control, persist_format, rollback_bytes
    from . import test_persist_media as vm
else:
    import arch_userspace, compare, cow_linux, linux_control, persist_format, rollback_bytes
    import test_persist_media as vm

_PATH = b'/persist/settings.db'
_QUERY = b"""PRAGMA integrity_check;
SELECT 'FORM SQL RECORD ' || value || ' ' || revision || ' ' || length(pad)
  FROM settings WHERE id = 1 AND pad = zeroblob(8251);
SELECT 'FORM SQL COUNT ' || count(*) FROM settings;"""
_WRITE = b"""PRAGMA page_size=4096;
PRAGMA journal_mode=DELETE;
PRAGMA synchronous=EXTRA;
PRAGMA synchronous;
BEGIN IMMEDIATE;
CREATE TABLE settings(id INTEGER PRIMARY KEY, value TEXT, revision INTEGER, pad BLOB);
INSERT INTO settings VALUES(1, '%s', 1, zeroblob(8251));
COMMIT;
BEGIN IMMEDIATE;
UPDATE settings SET revision=9, value='discarded';
ROLLBACK;
BEGIN IMMEDIATE;
UPDATE settings SET revision=2 WHERE id=1 AND revision=1;
COMMIT;
"""
_DONE = b'FORM CONTROL DONE\n'
_MARKER = b'FORM SQL START\n'


def _token(token):
    if not isinstance(token, bytes) or not re.fullmatch(b'[0-9a-f]{32}', token):
        raise ValueError('expected a fresh hexadecimal challenge')


def _expected(token, write):
    _token(token)
    return (_MARKER + (b'delete\n3\n' if write else b'') + b'ok\nFORM SQL RECORD '
            + token + b' 2 8251\nFORM SQL COUNT 1\n' + _DONE)


def _script(token):
    # Shared by Linux and Form. Linux starts with an empty ramdisk directory;
    # Form has already mounted the namespace. Only a writer receives the key.
    if token is not None:
        _token(token)
        start = b'test -d /persist || /usr/bin/mkdir /persist\ntest ! -e /persist/settings.db\n'
        statement = (_WRITE % token) + _QUERY
        mode = b''
    else:
        start = b'test -f /persist/settings.db\n'
        statement = _QUERY
        mode = b'-readonly '
    # One contiguous terminal frame, so a late clocksource message cannot
    # be mistaken for part of the application's transaction transcript.
    return (vm._SHELL + b'export HOME=/\n' + start
            + b'result=$(/usr/bin/sqlite3 -batch -bail -noheader ' + mode + _PATH
            + b' "' + statement + b'") || exit 1\n'
            + b'test ! -e /persist/settings.db-journal\n'
            + b"printf 'FORM SQL START\\n%s\\nFORM CONTROL DONE\\n' \"$result\"\n"
            + b'/usr/bin/sleep 1\nexit 7\n')


def _linux(out, expected):
    if type(out) is not bytes or type(expected) is not bytes:
        raise ValueError('invalid transaction output')
    text = out.replace(b'\r\n', b'\n')
    if (not text.endswith(b'\n' + expected) or text.count(b'FORM SQL') != 3
            or text.count(_DONE) != 1):
        raise ValueError('missing or unexpected Linux database receipt')


def _files():
    return arch_userspace._files(('/bin/sh', '/usr/bin/mkdir', '/usr/bin/sleep', '/usr/bin/sqlite3'))


def _cold(work, loader, flat, volume, database, token):
    # No expected row, key, or database in the Form reader. Its sole input
    # is the very same second namespace. Do not credit another exit commit.
    fields = {**_files(), '/init': _script(None)}
    media = compare.carrier('journal', fields, work)
    if any(token in part or database in part for part in media):
        raise ValueError('reader contains the answer')
    read, final = vm._boot(work, loader, flat, media, volume)
    vm._check(read, 7, _expected(token, False))
    if final != volume:
        raise ValueError('read-only query changed the namespace')

    return fields


def _query(work, loader, flat, volume, database, token):
    fields = _cold(work, loader, flat, volume, database, token)
    # Linux cannot mount FORMV1. Reuse the reader but deliver the exact
    # unmodified file as guest data, not a DB connection in the host.
    carrier, expanded = compare.carrier('journal', {**fields, _PATH.decode(): database}, work)
    if expanded.count(database) != 1:
        raise ValueError('ambiguous Linux database carrier')
    serial = linux_control.boot(linux_control._KERNEL, carrier, work, expanded=expanded)
    _linux(serial, _expected(token, False))


def _writer(work):
    token = secrets.token_hex(16).encode('ascii')
    media = compare.carrier('journal', {**_files(), '/init': _script(token)}, work)
    serial = linux_control.boot(linux_control._KERNEL, media[0], work, expanded=media[1])
    _linux(serial, _expected(token, True))
    return token, media


def transaction(work, loader, flat):
    """Compare live SQL with Linux, then cold-query the two final bank receipts."""
    if __package__:
        from . import series_receipt
    else:
        import series_receipt
    token, media = _writer(work)
    blank = persist_format.initial()
    result, volume = vm._boot(work, loader, flat, media, blank)
    vm._check(result, 7, _expected(token, True))
    epoch, previous, newest = series_receipt.recent(blank, volume, 128 * 1024)
    database = rollback_bytes.check(previous, newest)
    _query(work, loader, flat, volume, database, token)
    print('SQLite rollback, commit, cold Form and Linux file query:',
          epoch, len(database), sha256(database).hexdigest(), flush=True)


_MOUNTED = (b'export HOME=/\n'
            + b'result=$(/usr/bin/sqlite3 -readonly -batch -bail -noheader /mnt/settings.db "'
            + _QUERY + b'") || exit 1\n'
            + b"printf 'BTRFS SQL %s\\n' \"$result\"\n")


def _disk_rows(marker, database, token):
    _token(token)
    if (type(marker) is not bytes or not re.fullmatch(rb'[a-f0-9]{32}\n', marker)
            or type(database) is not bytes or len(database) != 24576):
        raise ValueError('unexpected SQLite disk fixture')
    return cow_linux._expected({'marker': marker}) + [
        b'/mnt/settings.db 24576 644 0 0',
        sha256(database).hexdigest().encode('ascii') + b'  /mnt/settings.db',
        b'BTRFS SQL ok', b'FORM SQL RECORD ' + token + b' 2 8251', b'FORM SQL COUNT 1']


def btrfs(work, loader, flat):
    """No DB injection: both cold guests open the actual Form-written volume."""
    if __package__:
        from . import cow_history, cow_media
    else:
        import cow_history, cow_media
    marker = secrets.token_hex(16).encode('ascii') + b'\n'
    blank = cow_linux.initial(work, marker)
    start = cow_media.inspect(blank)
    token, media = _writer(work)
    if token in blank or any(marker in part for part in media):
        raise ValueError('unexpected challenge in initial fixture')
    result, volume = vm._boot(work, loader, flat, media, blank)
    vm._check(result, 7, _expected(token, True))
    snap = cow_media.inspect(volume)
    if snap.fsid != start.fsid or snap.generation < start.generation + 2:
        raise ValueError('missing Btrfs transactions')
    db, log = cow_history.checkpoint(volume)
    rollback_bytes.check_pages(db, log)
    _cold(work, loader, flat, volume, db, token)
    # Query only after the Linux checker, mount, type, size and file checks.
    # The image and kernel console are disposable. The initrd contains neither
    # the expected SQL value nor a database or marker copied out of the image.
    script = cow_linux._START + cow_linux._INVENTORY + _MOUNTED + cow_linux._UNMOUNT
    archive = cow_linux._control(script, ('/usr/bin/sqlite3',))
    if any(value in archive for value in (marker, db, token)):
        raise ValueError('Linux Btrfs reader contains the answer')
    cow_linux._check_image(work, volume, archive, _disk_rows(marker, db, token), data_bytes=24576)
    print('Btrfs SQLite: Form syncs, journal, database, two cold queries:',
          snap.generation - start.generation, len(log), len(db), sha256(db).hexdigest(), flush=True)
