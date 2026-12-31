"""Disposable Linux reference guest for trusted synthetic XPS probes only."""
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
import re
import selectors
import subprocess
import tempfile
import time

if __package__:
    from . import linux_nvme, scanout
    from .guest_build import run
    from .boot_volume import CMDLINE as _CMDLINE, DISPLAY_CMDLINE, NVME, ROOT_OPTIONS, VIRTIO, _gpt, populate
else:
    import linux_nvme, scanout
    from guest_build import run
    from boot_volume import CMDLINE as _CMDLINE, DISPLAY_CMDLINE, NVME, ROOT_OPTIONS, VIRTIO, _gpt, populate

_LIMIT = 64 << 20
# Exclusive to plain, in-image Arch systems. The low 32 bits of the
# digest bit count must hold the entire payload, including final padding.
EMBEDDED_LIMIT = (512 << 20) - 4096
_KERNEL = Path('/usr/lib/modules') / os.uname().release / 'vmlinuz'
_DONE = b'FORM CONTROL DONE'
_TERMINAL = re.compile(rb'(?m)^' + re.escape(_DONE) + rb'\r*\n')
_OVMF = Path('/usr/share/edk2/x64/OVMF.4m.fd')


@dataclass(frozen=True)
class Link:
    """Opaque guest target, never resolved on the host."""
    target: str

    def __post_init__(self):
        if (not isinstance(self.target, str) or not 1 <= len(self.target) <= 4095
                or not self.target.isascii() or not self.target.isprintable()):
            raise ValueError('expected 1..4095 printable ASCII link target bytes')


@dataclass(frozen=True)
class ObservedLink:
    """Direct-root digest only. This type is never accepted by _entry for host staging."""
    target: str

    def __post_init__(self):
        if (type(self.target) is not str or not 1 <= len(self.target.encode()) <= 4095
                or any(ord(c) < 32 or 127 <= ord(c) <= 159 for c in self.target)):
            raise ValueError('invalid UTF-8 symlink observation')


@dataclass(frozen=True)
class Mode:
    data: bytes | None
    permissions: int


def _entry(obj):
    explicit = type(obj) is Mode
    data = obj.data if explicit else obj
    if isinstance(data, Link) and not explicit:
        return data, 0o777
    if data is not None and (type(data) is not bytes if explicit else not isinstance(data, bytes)):
        raise ValueError('invalid file payload')
    executable = data is None or data.startswith((b'\x7fELF', b'#!'))
    allowed = ((0o500, 0o550, 0o555, 0o700, 0o750, 0o755) if executable else
               (0o400, 0o440, 0o444, 0o600, 0o640, 0o644))
    permissions = obj.permissions if explicit else allowed[-1]
    if type(permissions) is not int or permissions not in allowed:
        raise ValueError('invalid permissions for entry kind or executable signature')
    return data, permissions


def newc(files: dict[str, bytes | Link | None], *, groups=()) -> bytes:
    """Encode guest paths without extracting them. None is an explicit directory."""
    return _member(files, console=True, groups=groups)[0]


_DIRECT_NAMES = 8192


def _member(files, *, console, direct=False, groups=(), projections=(), owners=(), observed_modes=()):
    return _encode(files, console=console, direct=direct, groups=groups, projections=projections,
                   owners=owners, observed_modes=observed_modes, capacity=_LIMIT)


def embedded(files):
    """One plain, directly booted RAM system. No volume or disk projections."""
    return _encode(files, console=False, direct=True, groups=(), projections=(), owners=(),
                   observed_modes=(), capacity=EMBEDDED_LIMIT)[0]


def _encode(files, *, console, direct, groups, projections, owners, observed_modes, capacity):
    if type(groups) is not tuple or type(console) is not bool:
        raise ValueError('invalid hard-link groups or console setting')
    if type(direct) is not bool or (direct and console):
        raise ValueError('invalid direct archive setting')
    limit = _DIRECT_NAMES if direct else 4096
    dirs = {'/dev'} if console else set()
    devices = {'/dev/console': (5, 1), '/dev/null': (1, 3)} if console else {}
    if not isinstance(files, dict) or len(files) > limit:
        raise ValueError(f'expected at most {limit} files')
    targets = ("/home", "/var/log")
    if (type(projections) is not tuple or len(projections) > len(targets)
            or console and projections
            or any(type(p) is not str or p not in targets for p in projections)
            or len(set(projections)) != len(projections)):
        raise ValueError("invalid projections")
    zones = tuple(p for p in targets if p in projections)
    for p in zones:
        if p not in files or _entry(files[p]) != (None, 0o755):
            raise ValueError("expected explicit 0755 projection directory")

    def zone(path):
        return next((p for p in zones if path.startswith(p + "/")), None)

    leaves = {}
    for path, obj in files.items():
        if (not isinstance(path, str) or not path.startswith('/') or not path.isprintable()
                or len(path.encode()) > 4095
                or console and (not path.isascii() or isinstance(obj, Mode))):
            raise ValueError('invalid archive path or direct-only mode')
        if not console and type(obj) is ObservedLink:
            data, permissions = obj, 0o777
        else:
            data, permissions = _entry(obj)
        if data is not None:
            leaves[path] = data, permissions
        parts = path[1:].split('/')
        if (any(p in ('', '.', '..') or len(p.encode()) > 255 for p in parts)
                or parts[0] == 'TRAILER!!!' or path in devices):
            raise ValueError('invalid or reserved guest path')
        parent = path if data is None else path.rpartition('/')[0]
        while parent and parent not in dirs:
            dirs.add(parent)
            if len(dirs) > limit:
                raise ValueError('too many directories')
            parent = parent.rpartition('/')[0]
    if dirs.intersection(leaves) or dirs.intersection(devices):
        raise ValueError('non-directory parent')
    if len(dirs) + len(leaves) + len(devices) > (limit if zones else 8192):
        raise ValueError('too many archive entries')

    # Only explicit archive entries can carry observed guest ownership.
    if type(owners) is not tuple or len(owners) > len(files):
        raise ValueError('invalid archive owners')
    ownership = {}
    for item in owners:
        if type(item) is not tuple or len(item) != 3:
            raise ValueError('expected path, uid, gid')
        path, uid, gid = item
        if (type(path) is not str or path not in files or path in ownership
                or path == '/dev' or path.startswith('/dev/')
                or any(type(v) is not int or not 0 <= v <= 0xfffffffe for v in (uid, gid))):
            raise ValueError('invalid archive owner')
        ownership[path] = uid, gid

    # Post-write digest only. Never broaden the staging permissions in _entry.
    if (type(observed_modes) is not tuple or len(observed_modes) > len(files)
            or console and observed_modes
            or observed_modes and any(type(p) is not str for p in files)):
        raise ValueError('invalid observed modes')
    modes = {}
    reserved = ('dev', 'init', 'initrd', 'not-selected', 'not-home', 'not-log')
    for item in observed_modes:
        if type(item) is not tuple or len(item) != 2:
            raise ValueError('expected path, mode')
        path, mode = item
        if (type(path) is not str or type(mode) is not int or path in modes
                or path not in files or path in targets or path[1:].partition('/')[0] in reserved):
            raise ValueError('invalid observed mode path or type')
        obj = files[path]
        if obj is None:
            valid = mode in (0o770, 0o775)
        else:
            valid = (type(obj) is bytes and not obj.startswith((b'\x7fELF', b'#!'))
                     and mode in (0o660, 0o664))
        if not valid:
            raise ValueError('invalid observed mode for entry')
        modes[path] = mode

    links = {}
    for group in groups:
        if type(group) is not tuple or not 2 <= len(group) <= 128:
            raise ValueError('expected 2..128 hard-link paths')
        for path in group:
            if (type(path) is not str or path in links or path not in leaves
                    or type(leaves[path][0]) is not bytes or leaves[path] != leaves[group[0]]):
                raise ValueError('expected disjoint identical regular files')
            if zone(path) != zone(group[0]):
                raise ValueError("hard links cannot cross projection boundaries")
            if ownership.get(path, (0, 0)) != ownership.get(group[0], (0, 0)):
                raise ValueError('hard links must share ownership')
            if modes.get(path) != modes.get(group[0]):
                raise ValueError('hard links must share observed modes')
            links[path] = group

    out = bytearray()
    first = {}
    ino = 0

    def emit(path, mode, data=b'', major=0, minor=0):
        nonlocal ino
        ino += 1
        name = path[1:].encode() + b'\0'
        number = ino
        count = 2 if mode & 0o170000 == 0o40000 else 1
        if path in links:
            group = links[path]
            number = first.setdefault(group[0], ino)
            count = len(group)
            if number != ino:
                data = b''
        if path in modes:
            mode = (mode & 0o170000) | modes[path]
        uid, gid = ownership.get(path, (0, 0))
        fields = (number, mode, uid, gid, count, 0, len(data),
                  0, 0, major, minor, len(name), 0)
        if len(out) + 110 + len(name) + len(data) + 6 > capacity:
            raise ValueError('initramfs too large')
        out.extend(('070701' + ''.join(f'{v:08x}' for v in fields)).encode())
        for chunk in (name, data):
            out.extend(chunk)
            out.extend(b'\0' * (-len(out) % 4))

    for phase in (None, *zones):
        for path in sorted((d for d in dirs if zone(d) == phase), key=str.encode):
            emit(path, 0o40000 | _entry(files.get(path))[1])
        for path, dev in devices.items():
            emit(path, 0o20600, b'', *dev)
        for path in sorted((f for f in leaves if zone(f) == phase), key=str.encode):
            data, permissions = leaves[path]
            if type(data) is ObservedLink:
                emit(path, 0o120777, data.target.encode())
                continue
            if isinstance(data, Link):
                emit(path, 0o120777, data.target.encode('ascii'))
                continue
            emit(path, 0o100000 | permissions, data)
    records = len(out)
    emit('/TRAILER!!!', 0)
    out.extend(b'\0' * (-len(out) % 512))
    if len(out) > capacity:
        raise ValueError('padded initramfs too large')
    return bytes(out), records


def _serial(stream, timeout=90):
    end = time.monotonic() + timeout
    output = bytearray()
    reason = 'timeout'
    with selectors.DefaultSelector() as selector:
        selector.register(stream, selectors.EVENT_READ)
        while (remaining := end - time.monotonic()) > 0 and selector.select(remaining):
            chunk = os.read(stream.fileno(), 16384)
            if not chunk:
                reason = 'EOF'
                break
            start = max(0, len(output) - 32)
            output.extend(chunk)
            if len(output) > 4 << 20:
                reason = 'serial limit exceeded'
                break
            if b'kernel panic' in output[start:].lower():
                reason = 'kernel panic'
                break
            # A systemd log line quoting ExecStart is not service output.
            if _TERMINAL.search(output, start):
                return bytes(output)
    raise RuntimeError(f'Linux control failed ({reason}, expected {_DONE!r}): {bytes(output[-1200:])!r}')


def _plain(initrd):
    if (not isinstance(initrd, bytes) or len(initrd) > _LIMIT or not initrd.startswith(b'070701')
            or len(initrd) % 4 or not initrd.rstrip(b'\0').endswith(b'TRAILER!!!')):
        raise ValueError('expected bounded uncompressed newc')


def zstd(work, archive):
    """One deterministic, checksummed frame over our trusted newc fixture."""
    _plain(archive)
    frame = run(work, 'zstd', '--single-thread', '--check', '-q', '-c', data=archive)
    if len(frame) > _LIMIT or not frame.startswith(b'\x28\xb5\x2f\xfd'):
        raise ValueError('invalid compressed boot fixture')
    return frame


def _early():
    # Synthetic ordinary files only, never load the laptop's firmware or
    # microcode. Decoy markers must not be mistaken for member boundaries.
    return _member({'/early_cpio': b'1\n',
                    '/kernel/form/early': b'from-early\nTRAILER!!!\0\x28\xb5\x2f\xfd'}, console=False)


def early_frame(work, archive):
    """Prefix a checked late fixture with a plain, independently padded member."""
    early, records = _early()
    frame = zstd(work, archive)
    if len(early) + len(frame) > _LIMIT or records + len(archive) > _LIMIT:
        raise ValueError('combined initramfs too large')
    return early + frame, early[:records] + archive


def _paired(work, carrier, expanded):
    if type(carrier) is not bytes or type(expanded) is not bytes:
        return False
    if carrier.startswith(b'070701'):
        early, records = _early()
        if not expanded.startswith(early[:records]) or not carrier.startswith(early):
            return False
        return early_frame(work, expanded[records:]) == (carrier, expanded)
    return carrier == zstd(work, expanded)


def boot(kernel: Path, initrd: bytes, work: Path, *, expanded=None) -> bytes:
    """Boot only a plain archive or the exact paired, reproducible carrier."""
    if expanded is None:
        _plain(initrd)
    elif not _paired(work, initrd, expanded):
        raise ValueError('different compressed boot fixture')
    return _launch(kernel, work, initrd, None)


def boot_display(kernel, initrd, work, *, expanded, keys, expected_bar=0x80000000):
    if not _paired(work, initrd, expanded):
        raise ValueError('different compressed display fixture')
    return _launch(kernel, work, initrd, None, keys=keys, expected_bar=expected_bar)


def boot_root(kernel, work, tree):
    """No initramfs. This Linux package has built-in virtio-blk and Btrfs."""
    return _launch(kernel, work, None, tree)


def boot_nvme(kernel, work, tree, challenge):
    """Same generated filesystem as Form; early drivers only in this Linux control."""
    if not tree.selector or tree.selector != tree.fsid():
        raise ValueError('expected live filesystem UUID')
    if type(challenge) is not str or not re.fullmatch('[0-9a-f]{32}', challenge):
        raise ValueError('invalid challenge')
    archive = newc(linux_nvme.files(tree.selector))
    _plain(archive)
    if challenge.encode('ascii') in archive:
        raise ValueError('root challenge in early archive')
    return _launch(kernel, work, archive, tree), sha256(archive).hexdigest()


def _boot_evidence(output, direct, *, display=False, nvme_uuid=None):
    if (b'BdsDxe: starting Boot' not in output or b'efi: EFI v' not in output or
            b'Linux version ' + os.uname().release.encode() + b' ' not in output):
        raise RuntimeError('missing matching Linux version or EFI evidence')
    if nvme_uuid is not None:
        if not direct or display:
            raise ValueError('contradictory boot evidence requests')
        linux_nvme.evidence(output, nvme_uuid)
        return
    if direct:
        required = (b'/Pci(0x5,0x0)', b'Kernel command line: ' + ROOT_OPTIONS.encode(),
                    b'BTRFS info (device vda2):', b'VFS: Mounted root (btrfs filesystem) readonly',
                    b'Run /sbin/init as init process')
        if (not all(row in output for row in required) or b'Freeing initrd memory:' in output or
                b'Run /init as init process' in output):
            raise RuntimeError('missing direct Btrfs /sbin/init evidence')
    else:
        options = DISPLAY_CMDLINE if display else _CMDLINE
        entry = b'Kernel command line: initrd=\\initramfs-linux.img ' + options.encode()
        if (b'/NVMe(' not in output or entry not in output or b'Freeing initrd memory:' not in output
                or b'Run /init as init process' not in output):
            raise RuntimeError('missing NVMe, boot entry, ramdisk or /init evidence')


def _launch(kernel, work, initrd, tree, *, keys=None, expected_bar=0x80000000):
    display = keys is not None
    nvroot = tree is not None and initrd is not None
    if display and tree is not None:
        raise ValueError('unexpected root disk in display test')
    if kernel != _KERNEL or kernel.is_symlink() or not kernel.is_file():
        raise ValueError(f'expected installed {_KERNEL}')
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        with kernel.open('rb') as source:
            image = source.read(_LIMIT + 1)
        if not image or len(image) > _LIMIT:
            raise ValueError('invalid kernel size')
        if tree is None:
            _gpt(Path(tmp) / 'nvme.raw')
            populate(Path(tmp), image, initrd, display=display)
        elif nvroot:
            tree.populate_linux_nvme(Path(tmp), image, initrd)
        else:
            tree.populate(Path(tmp), image)
        cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults',
               '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max',
               '-smp', '1', '-m', '1536M', '-nic', 'none', '-display', 'none',
               '-monitor', 'none', '-serial', 'file:serial' if display else 'stdio', '-no-reboot',
               '-bios', _OVMF, *(NVME if tree is None or nvroot else VIRTIO)]
        if display:
            _, screen = scanout.run(Path(tmp), cmd, 90, linux=True, keys=keys,
                                    expected_bar=expected_bar)
            with (Path(tmp) / 'serial').open('rb') as stream:
                output = stream.read((4 << 20) + 1)
            if (len(output) > 4 << 20 or b'kernel panic' in output.lower()
                    or len(_TERMINAL.findall(output)) != 1):
                raise RuntimeError('invalid display control serial evidence')
            _boot_evidence(output, False, display=True)
            return output, screen
        with subprocess.Popen(cmd, cwd=tmp, env={'LC_ALL': 'C', 'TMPDIR': tmp}, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE) as child:
            try:
                output = _serial(child.stdout)
                _boot_evidence(output, tree is not None, nvme_uuid=tree.selector if nvroot else None)
                return output
            finally:
                child.terminate()
                try:
                    child.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    child.kill()
