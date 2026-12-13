#!/usr/bin/env python3
"""Publish one validated compiler artifact. See FormLang.Stage2.Artifact.

Assumes a private, completed source dump, a trusted destination directory
without concurrent writers and local POSIX rename semantics. Does not promise
power-loss durability or atomicity across multiple artifacts. See docs/M1-IO.md.
"""
import os
from pathlib import Path
import secrets
import stat
import sys
import tempfile


def _identity(parent, name):
    try:
        info = os.stat(name, dir_fd=parent, follow_symlinks=False)
    except FileNotFoundError:
        return None
    if not stat.S_ISREG(info.st_mode):
        raise ValueError('artifact destination is not a regular file')
    return info.st_dev, info.st_ino


def _commit(parent, name, data):
    prior = _identity(parent, name)
    # Even an absent destination must never be selected as the temporary name.
    prefix = 'artifact-' if name.startswith('.') else '.artifact-'
    stage = prefix + secrets.token_hex(16)
    created = None
    fd = os.open(stage, os.O_RDWR | os.O_CREAT | os.O_EXCL, 0o600, dir_fd=parent)
    try:
        try:
            info = os.fstat(fd)
            created = info.st_dev, info.st_ino
            if os.write(fd, data) != len(data):
                raise OSError('short artifact write')
            os.fsync(fd)
            if os.fstat(fd).st_size != len(data) or os.pread(fd, len(data), 0) != data:
                raise OSError('artifact readback mismatch')
        finally:
            os.close(fd)
        # Detect substitutions up to these checks. These are not locks.
        if created != _identity(parent, stage) or prior != _identity(parent, name):
            raise OSError('artifact entry changed during publication')
        os.replace(stage, name, src_dir_fd=parent, dst_dir_fd=parent)
    except BaseException:
        try:
            if created is None or created == _identity(parent, stage):
                os.unlink(stage, dir_fd=parent)
        except (OSError, ValueError):
            pass  # Best effort only. Report the original publication failure.
        raise


def publish(source, destination, expected=None):
    if expected is not None and expected < 0:
        raise ValueError('negative artifact length')
    with open(source, 'rb') as stream:
        data = stream.read(-1 if expected is None else expected + 1)
    if expected is not None and len(data) != expected:
        raise ValueError(f'invalid artifact length: expected {expected} bytes')

    directory, name = os.path.split(os.fsdecode(destination))
    if name in ('', '.', '..'):
        raise ValueError('expected artifact filename')
    parent = os.open(directory or '.', os.O_RDONLY | os.O_DIRECTORY)
    try:
        _commit(parent, name, data)
    finally:
        # A directory handle release error cannot undo a committed rename.
        try:
            os.close(parent)
        except OSError:
            pass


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
