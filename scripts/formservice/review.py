"""Build a local, unsigned review archive. Never install or approve a release."""
import argparse
from hashlib import sha256
from io import BytesIO
import os
from pathlib import Path
import subprocess
import tarfile
import tempfile

from snapshot import snapshot
from verify_tree import CHECKER, DIRS, FILES, fingerprint


def archive(root, stream):
    # Fixed order, permissions, timestamps and owner. No caches, account state,
    # anchors, external verifier, credentials, approval file or signing keys.
    digest = fingerprint(root, os.geteuid())
    copied = sha256(b'form-kernel-staging-v1\0')
    with tarfile.open(fileobj=stream, mode='w', format=tarfile.USTAR_FORMAT) as tar:
        for name in sorted(DIRS):
            item = tarfile.TarInfo('runtime' if name == '.' else 'runtime/' + name)
            item.type = tarfile.DIRTYPE
            item.mode = 0o555
            tar.addfile(item)
        for name in sorted(FILES):
            data = (root / name).read_bytes()
            copied.update(name.encode('ascii') + b'\0' + sha256(data).digest())
            item = tarfile.TarInfo('runtime/' + name)
            item.mode = 0o555 if name == CHECKER else 0o444
            item.size = len(data)
            tar.addfile(item, BytesIO(data))
    if copied.hexdigest() != digest or fingerprint(root, os.geteuid()) != digest:
        raise RuntimeError('review tree changed')
    return digest


def exercise(root):
    # No system toolchain, service accounts, or inherited Python imports.
    result = subprocess.run(['/usr/bin/python3', '-B', 'scripts/serverless/paired.py', '--check'],
                            cwd=root, env={'PATH': '/usr/bin', 'PYTHONNOUSERSITE': '1'},
                            capture_output=True, timeout=150, check=True)
    if not result.stdout.startswith(b'PASS: 10 paired ring3 boots, 20 invocations'):
        raise RuntimeError('missing paired runtime result')


def stage(destination):
    """Publish once into a trusted review directory, never overwrite a previous review."""
    if destination.exists() or destination.is_symlink():
        raise FileExistsError(destination)
    with tempfile.TemporaryDirectory(dir=destination.parent) as work:
        candidate = Path(work) / 'candidate.tar'
        with snapshot() as root:
            exercise(root)
            with candidate.open('xb') as out:
                digest = archive(root, out)
                out.flush()
                os.fsync(out.fileno())
        candidate.chmod(0o400)
        with candidate.open('rb') as source:
            checksum = sha256(source.read()).hexdigest()
        # link is atomic and refuses even a concurrent destination or dangling symlink.
        os.link(candidate, destination)
    return digest, checksum


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    digest, checksum = stage(args.output)
    print(f'UNAPPROVED development snapshot: {len(FILES)} files')
    print(f'archive_sha256={checksum}\nruntime_fingerprint={digest}')
