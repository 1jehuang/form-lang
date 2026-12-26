"""Disposable Linux reference guest for trusted synthetic XPS probes only."""
from dataclasses import dataclass
import os
from pathlib import Path
import re
import selectors
import subprocess
import tempfile
import time

if __package__:
    from . import scanout
    from .guest_build import run
    from .boot_volume import CMDLINE as _CMDLINE, DISPLAY_CMDLINE, NVME, ROOT_OPTIONS, VIRTIO, _gpt, populate
else:
    import scanout
    from guest_build import run
    from boot_volume import CMDLINE as _CMDLINE, DISPLAY_CMDLINE, NVME, ROOT_OPTIONS, VIRTIO, _gpt, populate

_LIMIT = 64 << 20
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


def newc(files: dict[str, bytes | Link | None]) -> bytes:
    """Encode guest paths without extracting them. None is an explicit directory."""
    return _member(files, console=True)[0]


def _member(files, *, console):
    dirs = {'/dev'} if console else set()
    devices = {'/dev/console': (5, 1), '/dev/null': (1, 3)} if console else {}
    if not isinstance(files, dict) or len(files) > 4096:
        raise ValueError('expected at most 4096 files')
    leaves = {}
    for path, obj in files.items():
        if (not isinstance(path, str) or not path.startswith('/') or not path.isprintable()
                or len(path.encode()) > 4095
                or console and (not path.isascii() or isinstance(obj, Mode))):
            raise ValueError('invalid archive path or direct-only mode')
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
            if len(dirs) > 4096:
                raise ValueError('too many directories')
            parent = parent.rpartition('/')[0]
    if dirs.intersection(leaves) or dirs.intersection(devices):
        raise ValueError('non-directory parent')
    if len(dirs) + len(leaves) + len(devices) > 8192:
        raise ValueError('too many archive entries')

    out = bytearray()
    ino = 0

    def emit(path, mode, data=b'', major=0, minor=0):
        nonlocal ino
        ino += 1
        name = path[1:].encode() + b'\0'
        fields = (ino, mode, 0, 0, 2 if mode & 0o170000 == 0o40000 else 1, 0, len(data),
                  0, 0, major, minor, len(name), 0)
        if len(out) + 110 + len(name) + len(data) + 6 > _LIMIT:
            raise ValueError('initramfs too large')
        out.extend(('070701' + ''.join(f'{v:08x}' for v in fields)).encode())
        for chunk in (name, data):
            out.extend(chunk)
            out.extend(b'\0' * (-len(out) % 4))

    for path in sorted(dirs, key=str.encode):
        emit(path, 0o40000 | _entry(files.get(path))[1])
    for path, dev in devices.items():
        emit(path, 0o20600, b'', *dev)
    for path in sorted(leaves, key=str.encode):
        data, permissions = leaves[path]
        if isinstance(data, Link):
            emit(path, 0o120777, data.target.encode('ascii'))
            continue
        emit(path, 0o100000 | permissions, data)
    records = len(out)
    emit('/TRAILER!!!', 0)
    out.extend(b'\0' * (-len(out) % 512))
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


def _boot_evidence(output, direct, *, display=False):
    if (b'BdsDxe: starting Boot' not in output or b'efi: EFI v' not in output or
            b'Linux version ' + os.uname().release.encode() + b' ' not in output):
        raise RuntimeError('missing matching Linux version or EFI evidence')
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
        else:
            tree.populate(Path(tmp), image)
        cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults',
               '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max',
               '-smp', '1', '-m', '512M', '-nic', 'none', '-display', 'none',
               '-monitor', 'none', '-serial', 'file:serial' if display else 'stdio', '-no-reboot',
               '-bios', _OVMF, *(NVME if tree is None else VIRTIO)]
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
                _boot_evidence(output, tree is not None)
                return output
            finally:
                child.terminate()
                try:
                    child.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    child.kill()
