"""Qualify a pinned Arch Linux bootstrap with the published launcher, offline.

Run after scripts/kernel/build.sh form-kernel. Supply the official, verified
archive used by arch_root.py (no extraction, host /etc, credentials or network).
Every command gets a new guest; the image is a read-only input, not a volume.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

import arch_root
import test_archlogin as login
import test_archtransaction as transaction
from test_distro_boot import BANNER, ENV, KERNEL


def image_check(image):
    with image.open('rb') as stream:
        if hashlib.file_digest(stream, 'sha256').hexdigest() != arch_root.IMAGE_SHA256:
            raise ValueError('wrong Arch newc SHA256')


def services(backend, image=None):
    # Each service suite gets a fresh guest using the same checked input.
    # Native mode checks unit graphs offline, never calling the host manager.
    extra = [] if image is None else ['--initramfs', image]
    for suite in ('units', 'stop', 'login', 'soft'):
        probe = Path(__file__).with_name(f'test_system_{suite}.py')
        subprocess.run([sys.executable, '-B', '-Werror', probe, backend, *extra],
                       check=True, timeout=210)


def guest(image, backend):
    cmd = [KERNEL, '--' + backend, '--report', '--memory', '2048', '--wall-ms', '120000']
    # Exercise legacy and explicit owner selection on precisely the same input.
    for uid, extra in ((1000, []), (0, ['--root'])):
        script = f'[[ $$ == 1 && $UID == {uid} && $EUID == {uid} ]] || exit 30\n' + arch_root.CHECK
        invocation = cmd + extra + ['--initramfs', image, '--', '/bin/bash', '--noprofile',
                                    '--norc', '-c', script]
        result = subprocess.run(invocation, env=ENV, input=b'', capture_output=True, timeout=150)
        if (result.returncode or result.stderr or
                result.stdout != BANNER + arch_root.OUTPUT + b'\nForm Kernel: exit 0x0 \n'):
            raise AssertionError(result)
        print(f'{backend}: Arch userspace PID 1, uid={uid}', flush=True)
    login.guest(image, backend)
    print(f'{backend}: agetty prompt, character erase and alarm shutdown', flush=True)
    services(backend, image)
    transaction.guest(image, backend)
    print(f'{backend}: stock pacman install, dependency protection, upgrade and removal', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        image = Path(tmp) / 'arch.cpio'
        count, size = arch_root.convert(args.archive, image)
        image_check(image)
        print(f'{count} entries, {size} bytes; Arch bootstrap and newc digests match', flush=True)
        login.native()
        services('native')
        transaction.native(image)
        print('Linux: terminal and package controls passed', flush=True)
        for backend in ('kvm', 'tcg'):
            guest(image, backend)
        image_check(image)


if __name__ == '__main__':
    main()
