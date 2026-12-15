#!/usr/bin/env python3
"""Standalone file publisher and controls for the native compiler."""
import os
from pathlib import Path
import sys
import tempfile

from native_artifact import publish


def selftest():
    from unittest.mock import patch
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        root = Path(tmp)
        source, target = root / 'new', root / 'old file'
        source.write_bytes(b'\x00\xff\r\n')
        target.write_bytes(b'prior')
        relative = os.path.relpath(target)

        def reject(path, size):
            before = set(root.iterdir())
            try:
                publish(path, relative, size)
            except (ValueError, OSError):
                with target.open('rb') as stream:
                    preserved = stream.read() == b'prior'
                if preserved and set(root.iterdir()) == before:
                    return
            raise AssertionError('error did not preserve destination or leaked a stage')

        reject(root / 'absent', 0)
        reject(source, 3)
        reject(source, 5)
        for name in ('fsync', 'replace'):
            with patch.object(os, name, side_effect=OSError('injected failure')):
                reject(source, 4)
        with patch.object(os, 'pread', return_value=b'corrupt'):
            reject(source, 4)
        # A hard link to the old inode must not observe an in-place update.
        old = root / 'link'
        os.link(target, old)
        publish(source, relative, 4)
        if target.read_bytes() != source.read_bytes() or old.read_bytes() != b'prior':
            raise AssertionError('failed binary replacement')
        source.write_bytes(b'')
        publish(source, target, 0)
        if target.read_bytes() != b'':
            raise AssertionError('failed empty replacement')
    print('PASS native artifact: exact binary and empty commits, error preservation')


if __name__ == '__main__':
    if sys.argv[1:] == ['--test']:
        selftest()
    elif len(sys.argv) in (3, 4):
        try:
            publish(sys.argv[1], sys.argv[2], int(sys.argv[3]) if len(sys.argv) == 4 else None)
        except (OSError, ValueError, OverflowError) as error:
            sys.exit(f'artifact publication failed: {error}')
    else:
        sys.exit('usage: native-artifact.py SOURCE DEST [EXPECTED_BYTE_COUNT] | --test')
