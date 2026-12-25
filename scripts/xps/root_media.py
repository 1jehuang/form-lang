"""A fresh Btrfs system tree, never a mounted disk or a copy of a live root."""
from dataclasses import dataclass
from hashlib import file_digest, sha256
from pathlib import Path

if __package__:
    from . import boot_volume as volume, linux_control
    from .guest_build import run
else:
    import boot_volume as volume
    import linux_control
    from guest_build import run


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
        if len(parts) > 32 or parts[0] in ('init', 'initrd'):
            raise ValueError('invalid tree depth or reserved name')
        for n in range(len(parts)):
            names.add(tuple(parts[:n + 1]))
    if len(names) > 128:
        raise ValueError('too many disk entries')
    return member


@dataclass(frozen=True)
class SystemTree:
    partition: Path
    digest: str
    # Independent statement only. Never placed on disk or in the boot image.
    archive: bytes

    def populate(self, d, kernel):
        if media(d, self.partition, kernel) != self.digest:
            raise ValueError('different root filesystem')


def prepare(work, files):
    """Build once for both controls. work is an exclusive temporary directory."""
    work = volume._directory(work)
    archive = expected(files)
    source = work / 'root'
    source.mkdir()
    tree = source / '@'
    tree.mkdir()
    # The top-level tree deliberately cannot run a working init.
    (source / 'not-selected').write_bytes(b'top-level tree\n')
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
        out.truncate(volume.ROOT_BYTES)
    # Only the mkfs child has a private user namespace. Map its own UID and
    # GID to zero on the guest tree, with no host privileges or chown.
    run(work, 'unshare', '--user', '--map-root-user', '--', 'mkfs.btrfs', '-q', '-K', '-n', '16384', '-s', '4096',
        '-m', 'dup', '-d', 'single', '--csum', 'crc32c', '--rootdir', 'root', '--subvol',
        'default:@', '--compress', 'zstd:3', 'root.btrfs')
    if image.stat().st_size != volume.ROOT_BYTES:
        raise ValueError('unexpected filesystem size')
    with volume._regular(image, 'rb') as src:
        return SystemTree(image, file_digest(src, 'sha256').hexdigest(), archive)


def media(d, partition, kernel):
    """Copy the selected synthetic partition into a new private GPT. No initrd."""
    if partition.name != 'root.btrfs':
        raise ValueError('expected fixture image')
    volume._directory(partition.parent)
    disk = d / 'nvme.raw'
    first, count = volume._gpt(disk, direct=True)
    # A small complete filesystem at the start of a laptop-sized partition.
    # Do not allocate, copy or walk the sparse remainder.
    start = (first + count) * 512
    zero = bytes(1 << 20)
    checksum = sha256()
    with volume._regular(disk, 'r+b') as dst, volume._regular(partition, 'rb') as src:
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
    volume.populate_root(d, kernel)
    return checksum.hexdigest()
