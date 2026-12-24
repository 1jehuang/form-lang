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
NVME = ('-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on',
        '-device', 'nvme,drive=boot,serial=FORMTCG,bootindex=1,bus=pcie.0,addr=0x5')
ROOT_BYTES = 256 << 20


def _layout():
    # Primary & backup tables each have 128 slots of 128 bytes.
    first = 2048
    count = 96 * 2048
    root = first + count
    sectors = ROOT_BYTES // 512
    n = count + sectors + 4096
    mbr = bytearray(512)
    mbr[446:462] = pack('<B3sB3sII', 0, b'\0\x02\0', 0xee, b'\xff'*3, 1, n-1)
    mbr[510:] = b'\x55\xaa'
    table = bytearray(128 * 128)
    table[:128] = pack('<16s16sQQQ72s', UUID('C12A7328-F81F-11D2-BA4B-00A0C93EC93B').bytes_le,
                       UUID('f4983a21-084f-48c1-8f77-1110bb2bcae4').bytes_le,
                       first, first + count - 1, 0, 'FORM'.encode('utf-16-le'))

    table[128:256] = pack('<16s16sQQQ72s', UUID('4F68BCE3-E8CD-4DB1-96E7-FBCAF984B709').bytes_le,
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


def _gpt(disk):
    if disk.name != 'nvme.raw':
        raise ValueError('unexpected guest disk name')
    first, count, size, primary, backup = _layout()
    with (_directory(disk.parent) / disk.name).open('xb') as f:
        f.truncate(size)
        f.write(primary)
        f.seek(size - len(backup))
        f.write(backup)
    return first, count


def _regular(path, mode):
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
        raise ValueError('expected single-link plain file')
    return open(
        path, mode, opener=lambda p, flags: os.open(p, flags | os.O_NOFOLLOW))


def populate(d: Path, kernel: bytes, initrd: bytes) -> None:
    """Caller owns the private directory exclusively throughout construction."""
    if (not all(type(x) is bytes and x for x in (kernel, initrd)) or
            len(kernel) + len(initrd) > 90 << 20):
        raise ValueError('invalid boot payloads')
    d = _directory(d)
    first, count, size, primary, backup = _layout()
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
        files = {
            'EFI/BOOT/BOOTX64.EFI': loader,
            'loader/loader.conf': b'default arch.conf\ntimeout 0\neditor no\n',
            'loader/entries/arch.conf': (
                'title Arch Linux\nlinux /vmlinuz-linux\ninitrd /initramfs-linux.img\n'
                f'options {CMDLINE}\n').encode('ascii'),
            'vmlinuz-linux': kernel,
            'initramfs-linux.img': initrd,
        }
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
