"""A fresh Btrfs system tree, never a mounted disk or a copy of a live root."""
from dataclasses import dataclass
from hashlib import file_digest, sha256
from pathlib import Path
from uuid import UUID

if __package__:
    from . import btrfs_fixture, boot_volume as volume, linux_control, sparse_root
    from .guest_build import run
else:
    import btrfs_fixture
    import boot_volume as volume
    import linux_control
    import sparse_root
    from guest_build import run


def system_bytes():
    """Fit the largest whole number of 4 KiB sectors before the backup GPT."""
    first, count, size, _, tail = volume._layout(direct=True)
    return (size - (first + count) * 512 - len(tail)) & -4096


# Only these relative aliases can become host-side fixture symlinks.
# Every possible expansion stays below the fresh subvolume directory.
# These describe the installed Arch /usr merge, not links copied off disk.
ALIASES = {
    '/sbin': 'usr/bin', '/bin': 'usr/bin', '/usr/sbin': 'bin',
    '/lib': 'usr/lib', '/lib64': 'usr/lib',
    '/usr/bin/init': '../lib/systemd/systemd', '/usr/bin/sh': 'bash',
    '/etc/systemd/system/default.target': 'form-check.target',
}


def expected(files):
    """Independent statement of the exact immutable tree delivered to the kernel."""
    if not isinstance(files, dict) or any(name in files for name in ('/init', '/initrd', '/not-selected')):
        raise ValueError('expected direct /sbin/init root')
    for name, obj in files.items():
        if obj is None or type(obj) is bytes:
            continue
        if type(obj) is not linux_control.Link or ALIASES.get(name) != obj.target:
            raise ValueError('unreviewed directory alias')
    init = files.get('/sbin/init')
    if files.get('/sbin') == linux_control.Link('usr/bin') and files.get('/usr/bin/init') == linux_control.Link('../lib/systemd/systemd'):
        init = files.get('/usr/lib/systemd/systemd')
    if type(init) is not bytes or not init.startswith((b'\x7fELF', b'#!')):
        raise ValueError('expected executable /sbin/init')
    member = linux_control._member(files, console=False)[0]
    names = set()
    for name in files:
        parts = name[1:].split('/')
        if len(parts) > 32 or parts[0] in ('init', 'initrd', 'not-selected', 'not-home', 'not-log'):
            raise ValueError('invalid tree depth or reserved name')
        for n in range(len(parts)):
            names.add(tuple(parts[:n + 1]))
    if len(names) > 4096:
        raise ValueError('too many disk entries')
    return member


@dataclass(frozen=True)
class SystemTree:
    partition: Path
    digest: str
    # Independent statement only. Never placed on disk or in the boot image.
    archive: bytes
    selector: str | None = None
    length: int = volume.ROOT_BYTES

    def by_uuid(self):
        return SystemTree(self.partition, self.digest, self.archive, self.fsid(), self.length)

    def fsid(self):
        """Fixture input only. The loader validates the disk independently."""
        image = self.partition
        if image.name != 'root.btrfs':
            raise ValueError('expected fixture image')
        volume._directory(image.parent)
        if self.length not in (volume.ROOT_BYTES, system_bytes()) or image.lstat().st_size != self.length:
            raise ValueError('wrong partition size')
        with volume._regular(image, 'rb') as src:
            src.seek(65536)
            block = src.read(4096)
        if (len(block) != 4096 or block[64:72] != b'_BHRfS_M' or
                not any(block[32:48]) or block[196:198] != bytes(2) or
                int.from_bytes(block[48:56], 'little') != 65536 or
                int.from_bytes(block[112:120], 'little') != self.length or
                block[:4] != btrfs_fixture._crc(block[32:])):
            raise ValueError('invalid fixture superblock')
        return str(UUID(bytes=block[32:48]))

    def populate(self, d, kernel, *, reject_rw=False):
        if self.selector is not None and self.selector != self.fsid():
            raise ValueError('stale filesystem selector')
        if media(d, self.partition, kernel, fsid=self.selector,
                 reject_rw=reject_rw, length=self.length) != self.digest:
            raise ValueError('different root filesystem')


def prepare_system(work, files):
    """Build the real logical-size, sparsely populated comparison filesystem."""
    return _prepare(work, files, siblings=True, length=system_bytes())


def prepare(work, files):
    """Compact media for byte-level corruption tests, never the system run."""
    # Leave default at top-level (5). Only an explicit selector finds @.
    return _prepare(work, files, siblings=True)


def prepare_default(work, files):
    """Regression fixture for the original single default subvolume."""
    return _prepare(work, files, siblings=False)


def _prepare(work, files, *, siblings, length=volume.ROOT_BYTES):
    """Build once for both controls. work is an exclusive temporary directory."""
    if length not in (volume.ROOT_BYTES, system_bytes()):
        raise ValueError('unexpected root geometry')
    work = volume._directory(work)
    archive = expected(files)
    source = work / 'root'
    source.mkdir()
    tree = source / '@'
    tree.mkdir()
    # The top-level tree deliberately cannot run a working init.
    with (source / 'not-selected').open('xb') as out:
        out.write(b'top-level tree\n')
    subvols = ('--subvol', 'default:@')
    if siblings:
        subvols = ('--subvol', '@', '--subvol', '@home', '--subvol', '@log')
        for name, marker, content in (('@home', 'not-home', b'home sibling\n'),
                                      ('@log', 'not-log', b'log sibling\n')):
            sibling = source / name
            sibling.mkdir()
            with (sibling / marker).open('xb') as out:
                out.write(content)
    paths = {tree}
    for name, data in sorted(files.items()):
        # expected() already validated every component and parent relationship.
        p = tree / name[1:]
        (p if data is None else p.parent).mkdir(parents=True, exist_ok=True)
        while p != tree:
            paths.add(p)
            p = p.parent
    for p in sorted(paths):
        data = None if p == tree else files.get('/' + str(p.relative_to(tree)))
        if data is None:
            p.chmod(0o755)
        elif type(data) is bytes:
            with p.open('xb') as out:
                out.write(data)
            p.chmod(0o755 if data.startswith((b'\x7fELF', b'#!')) else 0o644)
    # No host path is subsequently opened or chmod'ed through a link.
    # _member has ruled out any link/file parent of another tree entry.
    for name, data in files.items():
        if isinstance(data, linux_control.Link):
            (tree / name[1:]).symlink_to(data.target)
    image = work / 'root.btrfs'
    with image.open('xb') as out:
        out.truncate(length)
        if image.stat().st_blocks * 512 > 16 << 20:
            raise ValueError('expected sparse filesystem image')
    # Only the mkfs child has a private user namespace. Map its own UID and
    # GID to zero on the guest tree, with no host privileges or chown.
    run(work, 'unshare', '--user', '--map-root-user', '--', 'mkfs.btrfs', '-q', '-K', '-n', '16384', '-s', '4096',
        '-m', 'dup', '-d', 'single', '--csum', 'crc32c', '--rootdir', 'root',
        *subvols, '--compress', 'zstd:3', 'root.btrfs')
    if image.stat().st_size != length:
        raise ValueError('unexpected filesystem size')
    with volume._regular(image, 'rb') as src:
        digest = (file_digest(src, 'sha256').hexdigest() if length == volume.ROOT_BYTES
                  else sparse_root.stream(src, length))
    return SystemTree(image, digest, archive, length=length)


def media(d, partition, kernel, *, fsid=None, reject_rw=False, length=volume.ROOT_BYTES):
    """Copy the selected synthetic partition into a new private GPT. No initrd."""
    if partition.name != 'root.btrfs':
        raise ValueError('expected fixture image')
    volume._directory(partition.parent)
    if (length not in (volume.ROOT_BYTES, system_bytes()) or
            partition.lstat().st_size != length):
        raise ValueError('wrong partition size')
    disk = d / 'nvme.raw'
    first, count = volume._gpt(disk, direct=True)
    # _gpt created a fresh, exclusive disk with a zero data partition.
    start = (first + count) * 512
    with volume._regular(disk, 'r+b') as dst, volume._regular(partition, 'rb') as src:
        if length == volume.ROOT_BYTES:
            digest = _compact(src, dst, start)
        else:
            digest = sparse_root.stream(src, length, dst=dst, start=start)
    volume.populate_root(d, kernel, fsid=fsid, reject_rw=reject_rw)
    return digest


def _compact(src, dst, start):
    """Legacy flat digest for compact byte-mutation fixtures only."""
    zero = bytes(1 << 20)
    checksum = sha256()
    if src.seek(0, 2) != volume.ROOT_BYTES or src.seek(0) != 0:
        raise ValueError('wrong partition size')
    dst.seek(start)
    while chunk := src.read(len(zero)):
        checksum.update(chunk)
        if chunk == zero:
            dst.seek(len(chunk), 1)
        else:
            dst.write(chunk)
    if dst.tell() != start + volume.ROOT_BYTES:
        raise ValueError('short filesystem copy')
    return checksum.hexdigest()
