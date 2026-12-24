"""A single TCG-only XPS boot fixture. No physical disks, flash, network or host shares."""
from pathlib import Path
import subprocess
from struct import pack, unpack_from
import tempfile
from uuid import UUID
from zlib import crc32

if __package__:
    from .efi_kernel import application, require
    from .guest_build import run
    from .linux_control import _OVMF
else:
    from efi_kernel import application, require
    from guest_build import run
    from linux_control import _OVMF


ROOT_BYTES = 256 << 20
ROOT_ERRORS = ('PCI slot', 'controller', 'namespace', 'GPT', 'Btrfs', 'file', 'quiesce', 'digest',
               'NVMe completion wait exhausted', 'NVMe malformed or error completion')


def _gpt(disk):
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

    with disk.open('xb') as f:
        f.truncate(n * 512)
        f.write(mbr)
        f.write(header(1, n-1, 2))
        f.seek(2 * 512)
        f.write(table)
        f.seek((n-33) * 512)
        f.write(table)
        f.write(header(n-1, 1, n-33))
    return first, count


def media(d, image, initrd):
    # Exclusive new regular files in the per-guest directory. No external
    # paths, loop devices, mount, discard, forced overwrite or file sharing.
    source = d / 'root'
    source.mkdir()
    with (source / 'initrd').open('xb') as f:
        f.write(initrd)
    partition = d / 'root.btrfs'
    with partition.open('xb') as f:
        f.truncate(ROOT_BYTES)
    run(d, 'mkfs.btrfs', '-q', '-K', '-n', '16384', '-s', '4096', '-m', 'single', '-d', 'single',
        '--csum', 'crc32c', '--rootdir', 'root', 'root.btrfs')
    require(partition.stat().st_size == ROOT_BYTES, 'unexpected root filesystem size')
    first, count = _gpt(d / 'nvme.raw')
    # A sparse zero run needs no write. Preserve the full virtual length.
    zero = bytes(1 << 20)
    with (d / 'nvme.raw').open('r+b') as dst, partition.open('rb') as src:
        dst.seek((first + count) * 512)
        while chunk := src.read(len(zero)):
            if chunk != zero:
                dst.write(chunk)
            else:
                dst.seek(len(chunk), 1)
        require(dst.tell() == (first + count) * 512 + ROOT_BYTES, 'short filesystem copy')
    volume = 'nvme.raw@@' + str(first * 512)
    run(d, 'mformat', '-i', volume, '-F', '-H', str(first), '-T', str(count), '-v', 'FORM', '::')
    run(d, 'mmd', '-i', volume, '::/EFI', '::/EFI/BOOT')
    fallback = '::/EFI/BOOT/BOOTX64.EFI'
    run(d, 'mcopy', '-i', volume, 'boot.efi', fallback)
    require(run(d, 'mtype', '-i', volume, fallback) == image, 'ESP readback mismatch')


def decode(wire, code):
    """Entry.form's framed channels. Application text cannot forge a completion."""
    if len(wire) == 1 and 65 <= wire[0] < 65 + len(ROOT_ERRORS) and code == 1 + 2 * wire[0]:
        raise ValueError(f'Form root rejected: {ROOT_ERRORS[wire[0] - 65]}')
    streams = {1: bytearray(), 2: bytearray(), 3: bytearray()}
    p = 0
    while p + 3 <= len(wire):
        tag, size = unpack_from('<BH', wire, p)
        p += 3
        require(0 < size <= 16384 and p + size <= len(wire), 'bad record length')
        if tag == 4:
            require(size == 1 and p + 1 == len(wire), 'bad terminal frame')
            status = wire[p]
            require(code == 3 + 2 * min(status, 126), 'debug-exit status mismatch')
            require(streams[3].startswith(b'Form Kernel: x86_64\n'), 'missing kernel banner')
            return status, bytes(streams[1]), bytes(streams[2]), bytes(streams[3])
        require(tag in streams, 'invalid output stream')
        streams[tag].extend(wire[p:p+size])
        p += size
    raise ValueError('no terminal frame')


def boot(work, loader, supervisor, initrd):
    """Boot a verified test kernel with trusted synthetic guest input only."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        image = application(d, loader, supervisor, initrd)
        media(d, image, initrd)
        # A read-only namespace causes controller I/O errors during firmware
        # discovery. QEMU's upper layer is disposable, as is the GPT below it.
        cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
               '-machine', 'q35', '-accel', 'tcg,thread=single', '-cpu', 'max', '-m', '512',
               '-smp', '1', '-bios', _OVMF, '-display', 'none', '-nic', 'none', '-monitor', 'none',
               '-serial', 'file:serial', '-debugcon', 'file:wire',
               '-device', 'isa-debug-exit,iobase=0xf4,iosize=4',
               '-drive', 'file=nvme.raw,format=raw,if=none,id=boot,snapshot=on',
               '-device', 'nvme,drive=boot,serial=FORMTCG,bootindex=1,bus=pcie.0,addr=0x5']
        # Synchronous PRP reads up to 64 KiB plus a complete file digest under
        # TCG. Bound wall time as well as the separate guest polling budget.
        seconds = min(600, 90 + len(initrd) // (128 << 10))
        result = subprocess.run(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': tmp},
                                stdin=subprocess.DEVNULL, capture_output=True, timeout=seconds)
        require(not result.stderr, f'QEMU: {result.stderr[-512:]!r}')
        serial = (d / 'serial').read_bytes()
        require(b'BdsDxe: starting Boot' in serial and b'/NVMe(' in serial and
                b'Exception' not in serial and b'failed to' not in serial,
                f'OVMF did not start from the EFI volume: {serial[-512:]!r}')
        with (d / 'wire').open('rb') as stream:
            wire = stream.read((4 << 20) + 1)
        require(len(wire) <= 4 << 20, 'guest output limit exceeded')
        return decode(wire, result.returncode)
