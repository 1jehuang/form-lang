"""Disposable GPT and a single Type #1 entry in a private guest directory."""
from hashlib import sha256
import os
from pathlib import Path
import stat
from struct import pack
from uuid import UUID
from zlib import crc32

if __package__:
    from .guest_build import run
else:
    from guest_build import run

_BOOT = Path('/usr/lib/systemd/boot/efi/systemd-bootx64.efi')
_DIGEST = '08a90dd9953adf1e8da62c8c71505e35bba1e1f107bf5c3fd0fef115055d0035'
# The same entry, console, RAM disk and emulated namespace in both guests.
# No boot counting or persistent variable store. Never a host path.
CMDLINE = 'console=ttyS0,115200 loglevel=7 rdinit=/init panic=1 noapic'
# Activate the Linux framebuffer console rather than a deferred shadow
# surface. Both display guests receive these very same boot options.
DISPLAY_CMDLINE = CMDLINE + ' fbcon=nodefer'
NVME = ('-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on',
        '-device', 'nvme,drive=boot,serial=FORMTCG,bootindex=1,bus=pcie.0,addr=0x5')
VIRTIO = (*NVME[:-1], 'virtio-blk-pci,drive=boot,bootindex=1,bus=pcie.0,addr=0x5')
ROOT_OPTIONS = ('root=PARTUUID=587e3ae9-3423-4db2-ab6c-12015391a569 rootfstype=btrfs ro '
                'rootflags=subvol=@ rootwait=5 console=ttyS0,115200 loglevel=7 panic=1 noapic '
                'systemd.log_target=console systemd.log_color=0')
ROOT_BYTES = 256 << 20


def _layout(*, direct=False):
    # Primary & backup tables each have 128 slots of 128 bytes.
    first = 2048
    count = 2097152 if direct else 96 * 2048
    root = first + count
    if direct:
        n = 8001573552
        sectors = n - 33 - root  # UEFI 2.11 GPT: last usable LBA inclusive.
        kind = UUID("0fc63daf-8483-4772-8e79-3d69d8477de4")
    else:
        sectors = ROOT_BYTES // 512
        n = count + sectors + 4096
        kind = UUID("4F68BCE3-E8CD-4DB1-96E7-FBCAF984B709")
    mbr = bytearray(512)
    mbr[446:462] = pack('<B3sB3sII', 0, b'\0\x02\0', 0xee, b'\xff'*3, 1, min(n-1, 0xffffffff))
    mbr[510:] = b'\x55\xaa'
    table = bytearray(128 * 128)
    table[:128] = pack('<16s16sQQQ72s', UUID('C12A7328-F81F-11D2-BA4B-00A0C93EC93B').bytes_le,
                       UUID('f4983a21-084f-48c1-8f77-1110bb2bcae4').bytes_le,
                       first, first + count - 1, 0, 'FORM'.encode('utf-16-le'))

    table[128:256] = pack('<16s16sQQQ72s', kind.bytes_le,
                          UUID('587e3ae9-3423-4db2-ab6c-12015391a569').bytes_le,
                          root, root + sectors - 1, 0, 'root'.encode('utf-16-le'))

    def header(here, twin, entries):
        hdr = pack('<8sIIIIQQQQ16sQIII', b'EFI PART', 65536, 92, 0, 0, here,
                   twin, 34, n-34, UUID('9c8bc42a-5a71-4cb7-bcd3-b6c5698a2166').bytes_le,
                   entries, 128, 128, crc32(table))
        return hdr[:16] + pack('<I', crc32(hdr)) + hdr[20:]

    primary = mbr + header(1, n-1, 2).ljust(512, b'\0') + table
    backup = table + header(n-1, 1, n-33).ljust(512, b'\0')
    return first, count, n * 512, primary, backup


def _directory(d):
    d = d.absolute()
    for part in (*reversed(d.parents), d):
        if part.name == '..' or not stat.S_ISDIR(part.lstat().st_mode):
            raise ValueError('expected plain guest directory')
    return d


def _gpt(disk, *, direct=False):
    if disk.name != 'nvme.raw':
        raise ValueError('unexpected guest disk name')
    first, count, size, primary, backup = _layout(direct=direct)
    with (_directory(disk.parent) / disk.name).open('xb') as f:
        os.ftruncate(f.fileno(), size)
        f.write(primary)
        f.seek(size - len(backup))
        f.write(backup)
        f.flush()
        if direct and os.fstat(f.fileno()).st_blocks * 512 > 16 << 20:
            raise ValueError("expected sparse GPT")
    return first, count


def _regular(path, mode):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise ValueError('expected single-link plain file')
    return open(
        path, mode, opener=lambda p, flags: os.open(p, flags | os.O_NOFOLLOW))


def _volume_options(selection) -> str:
    """Closed test cases for an initrd plus a disposable second namespace."""
    if type(selection) is not tuple or len(selection) != 2:
        raise ValueError('expected a filesystem UUID and a control name')
    fsid, case = selection
    if (type(fsid) is not str or len(fsid) != 36 or type(case) is not str or
            not UUID(fsid).int or str(UUID(fsid)) != fsid):
        raise ValueError('expected a canonical nonzero Btrfs UUID')
    key = 'root=UUID='
    tail = ' rootfstype=btrfs rw'
    at_tail = ' rootfstype=btrfs rootflags=subvol=@ rw'
    request = key + fsid + tail
    controls = {
        'at': key + fsid + at_tail,
        'atupper': key + fsid.upper() + at_tail,
        'atbad': key + fsid + ' rootfstype=btrfs rootflags=subvol=X rw',
        'mount': request,
        'upper': key + fsid.upper() + tail,
        'hex': key + 'g' + fsid[1:] + tail,
        'dash': key + fsid[:8] + '0' + fsid[9:] + tail,
        'zero': key + str(UUID(int=0)) + tail,
        'mode': request[:-2] + 'ro',
        'type': key + fsid + ' rootfstype=tmpfs rw',
        'extra': request + ' noapic',
        'duplicate': request + ' ' + request,
        'short': key + fsid,
        'bare': 'noapic rw',
    }
    if case not in controls:
        raise ValueError('unknown volume control')
    return controls[case]


def populate(d: Path, kernel: bytes, initrd: bytes, *, display=False, volume_root=None) -> None:
    """Caller owns the private directory exclusively throughout construction."""
    if (not all(type(x) is bytes and x for x in (kernel, initrd)) or
            len(kernel) + len(initrd) > 90 << 20):
        raise ValueError('invalid boot payloads')
    _populate(d, kernel, initrd, display=display, volume_root=volume_root)


def root_options(fsid: str | None = None, *, reject_rw: bool = False) -> str:
    """Select a generated disk by PARTUUID or its exact filesystem UUID."""
    if type(reject_rw) is not bool or (reject_rw and fsid is None):
        raise ValueError('expected boolean negative control with filesystem UUID for rw')
    if fsid is None:
        return ROOT_OPTIONS
    if type(fsid) is not str or len(fsid) != 36:
        raise ValueError('expected canonical disk UUID')
    key = UUID(fsid)
    if key.int == 0 or str(key) != fsid:
        raise ValueError('expected canonical disk UUID')
    # Unlike PARTUUID mode, the real filesystem ID is bound after Btrfs
    # validation. Exercise the implicit filesystem type used on the XPS.
    suffix = ROOT_OPTIONS.split(' ', 1)[1].removeprefix('rootfstype=btrfs ')
    options = 'root=UUID=' + fsid + ' ' + suffix
    if reject_rw:  # Negative control only. Change exactly one byte.
        tokens = options.split()
        if tokens.count('ro') != 1 or ' ro ' not in options or 'rw' in tokens:
            raise ValueError('expected a single ro root mode')
        return options.replace(' ro ', ' rw ', 1)
    return options


def populate_root(d: Path, kernel: bytes, *, fsid: str | None = None,
                  reject_rw: bool = False) -> None:
    """Write a direct root entry in an exclusively owned guest directory."""
    if type(kernel) is not bytes or not kernel or len(kernel) > 90 << 20:
        raise ValueError('invalid boot payloads')
    _populate(d, kernel, None, fsid=fsid, reject_rw=reject_rw)


def _linux_payload(kernel, initrd, fsid):
    # Framing only. Caller supplies the fixed bootstrap contents.
    if (type(kernel) is not bytes or not kernel or type(initrd) is not bytes or
            len(initrd) > 64 << 20 or len(kernel) + len(initrd) > 90 << 20 or
            len(initrd) % 4 or not initrd.startswith(b'070701') or
            not initrd.rstrip(b'\0').endswith(b'TRAILER!!!')):
        raise ValueError('invalid Linux NVMe payloads')
    return root_options(fsid)


def populate_linux_nvme(d: Path, kernel: bytes, initrd: bytes, *, fsid=None) -> None:
    _populate(d, kernel, initrd, fsid=fsid, linux_nvme=True)


def _populate(d: Path, kernel: bytes, initrd: bytes | None, *,
              display=False, fsid=None, reject_rw=False, linux_nvme=False, volume_root=None) -> None:
    selected = None
    if volume_root is not None:
        if (initrd is None or fsid is not None or display is not False or
                reject_rw is not False or linux_nvme is not False):
            raise ValueError('volume selection requires a plain initrd fixture')
        selected = _volume_options(volume_root)
    if initrd is not None and reject_rw is not False:
        raise ValueError('rw negative control requires direct root')
    if linux_nvme:
        if display is not False or reject_rw is not False:
            raise ValueError('Linux NVMe requires normal read-only boot')
        direct_options = _linux_payload(kernel, initrd, fsid)
    else:
        direct_options = root_options(fsid, reject_rw=reject_rw) if initrd is None else None
    d = _directory(d)
    first, count, size, primary, backup = _layout(direct=direct_options is not None)
    with _regular(d / 'nvme.raw', 'r+b') as disk:
        if (disk.seek(0, 2) != size or disk.seek(0) != 0 or
                disk.read(first * 512) != primary.ljust(first * 512, b'\0') or
                disk.seek(-len(backup), 2) != size - len(backup) or
                disk.read() != backup):
            raise ValueError('unexpected GPT')
        disk.seek(first * 512)
        zero = bytes(1 << 20)
        for _ in range(count * 512 // len(zero)):
            if disk.read(len(zero)) != zero:
                raise ValueError('stale ESP')
        with _regular(_directory(_BOOT.parent) / _BOOT.name, 'rb') as src:
            loader = src.read(2 << 20)
            if src.read(1) or sha256(loader).hexdigest() != _DIGEST:
                raise ValueError('unexpected systemd-boot build')
        entry = 'title Arch Linux\nlinux /vmlinuz-linux\n'
        if initrd is None:
            entry += f'options {direct_options}\n'
        else:
            options = direct_options or selected or (DISPLAY_CMDLINE if display else CMDLINE)
            entry += f'initrd /initramfs-linux.img\noptions {options}\n'
        files = {
            'EFI/BOOT/BOOTX64.EFI': loader,
            'loader/loader.conf': b'default arch.conf\ntimeout 0\neditor no\n',
            'loader/entries/arch.conf': entry.encode('ascii'),
            'vmlinuz-linux': kernel,
        }
        if initrd is not None:
            files['initramfs-linux.img'] = initrd
        # Empty HOME for mtools. Fixed relative path inside the exclusive guest directory.
        home = d / 'bls-home'
        home.mkdir(mode=0o700)
        image = f'../nvme.raw@@{first * 512}'
        run(home, 'mformat', '-i', image, '-F', '-H', str(first), '-T', str(count), '-v', 'FORM', '::')
        run(home, 'mmd', '-i', image, '::/EFI', '::/EFI/BOOT', '::/loader', '::/loader/entries')
        for name, data in files.items():
            run(home, 'mcopy', '-i', image, '-', '::/' + name, data=data)
        for name, data in files.items():
            if run(home, 'mtype', '-i', image, '::/' + name) != data:
                raise ValueError(f'ESP readback mismatch: {name}')
