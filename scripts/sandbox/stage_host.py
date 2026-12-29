"""Build a disabled, account-specific filesystem overlay. No root or AWS needed.

Never install, enable services, create host keys, or touch the state volume here.
The trusted image builder installs the verified files with root:root ownership.
"""
import os
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import build
import serve


def stage(release, pin, account, volume, output):
    build.check(re.fullmatch('[0-9a-f]{64}', account), 'expected account SHA256')
    build.check(re.fullmatch('vol-[0-9a-f]{17}', volume), 'expected EBS ID')
    build.check(not output.exists() and not output.is_symlink(), 'destination must be new')
    serve.inventory(release, pin, release.lstat().st_uid)
    with tempfile.TemporaryDirectory(dir=output.parent) as private:
        base = Path(private) / 'overlay'
        base.mkdir(mode=0o700)
        copy = base / serve.RELEASE.relative_to('/')
        copy.mkdir(parents=True)
        for name in sorted(serve.FILES | {'SHA256SUMS'}):
            shutil.copyfile(release / name, copy / name)
            (copy / name).chmod(0o555 if name in serve.EXECUTABLE else 0o444)
        copy.chmod(0o555)
        serve.inventory(copy, pin, os.geteuid())
        approval = serve.APPROVAL.relative_to('/')
        files = dict(serve.policy(copy, volume))
        files[approval] = f'{account} {volume} {pin}\n'.encode('ascii')
        files[approval.with_name('drain')] = b''
        for relative, data in files.items():
            path = base / relative
            path.parent.mkdir(parents=True, exist_ok=True)
            with path.open('xb') as target:
                target.write(data)
            path.chmod(0o444)
        for path in base.rglob('*'):
            if path.is_dir() and path != copy:
                path.chmod(0o755)
        serve.verify_policy(copy, volume, base, os.geteuid())
        build.run('mv', '-nT', '--', base, output)
        build.check(not base.exists(), 'destination already exists')


if __name__ == '__main__':
    if len(sys.argv) != 6:
        sys.exit('usage: stage_host.py RELEASE SHA256 ACCOUNT_SHA256 VOLUME_ID NEW_DIRECTORY')
    os.umask(0o077)
    stage(Path(sys.argv[1]).absolute(), *sys.argv[2:5], Path(sys.argv[5]).absolute())
    print('Staged disabled Form host overlay. No keys, data volume, listener or registration created.')
