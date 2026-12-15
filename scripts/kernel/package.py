"""Export a resident runtime or verify it against an independent reference.

Run this trusted file outside the candidate with /usr/bin/python3 -IBS.
Neither operation imports, starts or approves anything from the runtime.
"""
import argparse
from contextlib import ExitStack
from hashlib import sha256
import hmac
import json
import os
from pathlib import Path
import sqlite3
import stat
import subprocess
import sys


FORMAT = 'form-resident-runtime-v1'
CHECKER = '.lake/build/bin/residentCheck'
IMAGE = '.lake/serverless/resident.elf'
# Independent of the candidate's machine.py and of any supplied report.
IMAGE_SHA256 = '17ce873b23954fc84ccaee22c720238dc7941182c6dbccd36665accbd8a8b657'
FILES = (CHECKER, IMAGE, 'scripts/kernel/serve.py', 'scripts/kernel/service.py',
         'scripts/kernel/machine.py',
         *(f'scripts/serverless/{name}.py' for name in
           ('anchor', 'endpoint', 'guard', 'ingress', 'inventory', 'isolation', 'paired', 'supervisor')))
DIRS = sorted({p.as_posix() for name in FILES for p in Path(name).parents})


def mode(name):
    return 0o555 if name == CHECKER else 0o444


def read_file(path, modes=(), limit=64 * 1024**2):
    st = path.lstat()
    if (not stat.S_ISREG(st.st_mode) or st.st_nlink != 1 or not 0 < st.st_size <= limit
            or st.st_uid != os.geteuid() or (modes and stat.S_IMODE(st.st_mode) not in modes)):
        raise ValueError(f'unsafe file: {path}')
    with path.open('rb') as src:
        if not os.path.samestat(st, os.fstat(src.fileno())):
            raise ValueError('file changed while opening')
        data = src.read(st.st_size + 1)
    if len(data) != st.st_size:
        raise ValueError('file changed while reading')
    return data


def versions():
    # Probe only trusted system tools, never the checker, guest or a candidate PATH.
    def version(tool):
        out = subprocess.check_output(['/usr/bin/' + tool, '--version'], cwd='/',
                                      env={'PATH': '/usr/bin', 'LC_ALL': 'C'},
                                      stdin=subprocess.DEVNULL, timeout=5, text=True)
        return out.splitlines()[0]

    host = os.uname()
    if (host.sysname, host.machine) != ('Linux', 'x86_64'):
        raise ValueError('expected an x86-64 Linux host')
    return {'linux_x86_64': host.release, 'libc': os.confstr('CS_GNU_LIBC_VERSION'),
            'python': sys.version.split()[0], 'sqlite': sqlite3.sqlite_version,
            'prlimit': version('prlimit'), 'qemu': version('qemu-system-x86_64')}


def report(root):
    """Like formservice/verify_tree.py, check parents before visiting children."""
    if not root.is_absolute() or root.resolve(strict=True) != root:
        raise ValueError('noncanonical runtime path')
    remaining = (set(FILES) | set(DIRS)) - {'.'}
    for name in DIRS:
        directory = root / name
        st = directory.lstat()
        if (not stat.S_ISDIR(st.st_mode) or st.st_uid != os.geteuid()
                or stat.S_IMODE(st.st_mode) != 0o555):
            raise ValueError(f'unsafe directory: {name}')
        with os.scandir(directory) as entries:
            for entry in entries:
                child = (Path(name) / entry.name).as_posix()
                if child not in remaining:
                    raise ValueError('unexpected runtime entry')
                remaining.remove(child)
    if remaining:
        raise ValueError('missing runtime entry')

    files = {}
    digest = sha256(FORMAT.encode('ascii') + b'\0')
    for name in sorted(FILES):
        data = read_file(root / name, (mode(name),))
        content = sha256(data)
        if name == IMAGE and (len(data) != 105928 or content.hexdigest() != IMAGE_SHA256):
            raise ValueError('resident.elf differs from the checked witness')
        files[name] = content.hexdigest()
        digest.update(name.encode('ascii') + b'\0' + content.digest())
    record = dict(format=FORMAT, files=files, content_sha256=digest.hexdigest(), versions=versions())
    return (json.dumps(record, sort_keys=True, indent=2) + '\n').encode('ascii')


def export(root):
    """Copy only the required imports and two prebuilt artifacts, never overwrite."""
    source = Path(__file__).resolve().parents[2]
    if (not root.is_absolute() or root.parent.resolve(strict=True) != root.parent
            or root.is_relative_to(source)):
        raise ValueError('use a canonical destination outside the checkout')
    parent = root.parent.stat()
    if parent.st_uid != os.geteuid() or stat.S_IMODE(parent.st_mode) != 0o700:
        raise ValueError('expected a private parent directory')
    with ExitStack() as cleanup:
        for name in DIRS:  # '.' first: an existing destination always fails.
            directory = root / name
            directory.mkdir(mode=0o700)
            cleanup.callback(directory.rmdir)
        for name in FILES:
            src, dest = source / name, root / name
            if src.resolve(strict=True) != src:
                raise ValueError(f'linked source: {name}')
            with dest.open('xb') as out:
                cleanup.callback(dest.unlink)
                out.write(read_file(src))
            dest.chmod(mode(name))
        for name in DIRS:
            directory = root / name
            directory.chmod(0o555)
            cleanup.callback(directory.chmod, 0o700)
        result = report(root)
        cleanup.pop_all()
        return result


def verify(root, reference):
    if (not reference.is_absolute() or reference.resolve(strict=True) != reference
            or reference.is_relative_to(root)):
        raise ValueError('expected a separate canonical reference')
    expected = read_file(reference, (0o400, 0o444), limit=16384)
    actual = report(root)
    if not hmac.compare_digest(actual, expected):
        raise ValueError('runtime contents or versions differ from reference')
    return actual


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    build = commands.add_parser('export', help='create a new tree and print its unapproved report')
    build.add_argument('runtime', type=Path)
    check = commands.add_parser('verify', help='compare with a trusted external report before entry')
    check.add_argument('runtime', type=Path)
    check.add_argument('reference', type=Path)
    args = parser.parse_args()
    try:
        result = export(args.runtime) if args.command == 'export' else verify(args.runtime, args.reference)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        parser.exit(1, f'resident runtime: {error}\n')
    sys.stdout.buffer.write(result)
