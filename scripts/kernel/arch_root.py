"""Offline Arch Linux bootstrap -> Form kernel newc (Python 3.14+).

Obtain archlinux-bootstrap-x86_64.tar.zst and .sig from the official
geo.mirror.pkgbuild.com/iso/2026.12.01/ release over HTTPS. Check sha256sums.txt
and verify with gpgv --keyring /absolute/path/to/dearmored-archlinux.gpg FILE.sig FILE
using a trusted Arch keyring and checking the release signing fingerprint
3E80CA1A8B89F69CBA57D98A76A5EF9054449A5C. The converter pins those exact bytes.

python3 arch_root.py archlinux-bootstrap-x86_64.tar.zst /absolute/path/arch.cpio
Pass the image to --initramfs and ['/bin/bash', '-c', CHECK] after --.
Require status 0 and OUTPUT between the kernel banner and exit line.
Never run the payload or CHECK on the host. No extraction, overlay or host ELF.
Only file contents, symlink targets and basic metadata are represented. Hard
links become independent files (kernel requires nlink=1), not shared inodes.
"""
import argparse
from pathlib import Path

if __package__:
    from . import rootfs
else:
    import rootfs

ROOT = 'root.x86_64'
SIZE = 127777964
SHA256 = '9aae9261f3cbbbec396f73ca0173834f0f451e33679ad753f1a80a0dec7eeb0c'
IMAGE_SHA256 = '38950ce4b701049a8ef04db06e377b150d73fd8c6ffd25acc18daa10d214c2fa'
LIMIT = rootfs.LIMIT
METADATA = ('version', 'pkglist.x86_64.txt')
CHECK = r'''set -eu -o pipefail
export LC_ALL=C PATH=/usr/bin
. /etc/os-release
[ "$ID" = arch ]
[ -x /lib64/ld-linux-x86-64.so.2 ]
/usr/bin/env -i LC_ALL=C /bin/sh -ec '/usr/bin/cat /etc/os-release' | /usr/bin/grep -x 'ID=arch'
printf 'arch userspace ok\n'
'''
OUTPUT = b'ID=arch\narch userspace ok\n'


def write_image(archive, out):
    return rootfs.write_image(archive, out, root=ROOT, metadata=METADATA, limit=LIMIT)


def convert(source, image):
    return rootfs.convert(source, image, SHA256, size=SIZE, root=ROOT, metadata=METADATA,
                          limit=LIMIT)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('image', type=Path)
    args = parser.parse_args()
    count, size = convert(args.source, args.image)
    print(f'{count} entries, {size} bytes')
