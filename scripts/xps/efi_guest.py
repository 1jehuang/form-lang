"""A single TCG-only XPS boot fixture. No physical disks, flash, network or host shares."""
import os
from pathlib import Path
import re
import selectors
import subprocess
from struct import pack, unpack_from
import tempfile
import time

if __package__:
    from . import live_console, nvme_topology, scanout
    from .boot_volume import NVME, ROOT_BYTES, VIRTIO, _gpt, populate
    from .efi_kernel import application, require
    from .guest_build import run
    from .linux_control import _OVMF
else:
    import live_console, nvme_topology, scanout
    from boot_volume import NVME, ROOT_BYTES, VIRTIO, _gpt, populate
    from efi_kernel import application, require
    from guest_build import run
    from linux_control import _OVMF


ROOT_ERRORS = ('PCI slot', 'controller', 'namespace', 'GPT', 'Btrfs', 'file', 'quiesce', 'digest',
               'NVMe completion wait exhausted', 'NVMe malformed or error completion',
               'Linux EFI RAM disk protocol', 'Zstandard frame', 'expanded digest',
               'direct root options', 'firmware disk', 'root PARTUUID', 'disk Btrfs',
               'disk subvolume', 'disk inode or data', 'disk directory', 'disk archive', 'root UUID',
               'persistent namespace')


def _bls(d, image, initrd, *, display=False, volume_root=None):
    # No disk-root fallback is possible here: partition two stays empty.
    _gpt(d / 'nvme.raw')
    populate(d, image, initrd, display=display, volume_root=volume_root)


def media(d, image, initrd):
    # Exclusive new regular files in the per-guest directory. No external
    # paths, loop devices, mount, discard, forced overwrite or file sharing.
    source = d / 'root'
    source.mkdir()
    # A valid top-level file is deliberately different. Only following
    # the root tree's default entry should yield the expected archive.
    with (source / 'initrd').open('xb') as f:
        f.write(b'not the selected archive')
    subvolume = source / '@'
    subvolume.mkdir()
    with (subvolume / 'initrd').open('xb') as f:
        f.write(initrd)
    partition = d / 'root.btrfs'
    with partition.open('xb') as f:
        f.truncate(ROOT_BYTES)
    run(d, 'mkfs.btrfs', '-q', '-K', '-n', '16384', '-s', '4096', '-m', 'dup', '-d', 'single',
        '--csum', 'crc32c', '--rootdir', 'root', '--subvol', 'default:@',
        '--compress', 'zstd:3', 'root.btrfs')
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


class RootRejected(ValueError):
    """One loader byte paired with its exact debug-exit status, not a host error."""

    def __init__(self, reason):
        super().__init__(f'Form root rejected: {reason}')
        self.reason = reason


def decode(wire, code):
    """Entry.form's framed channels. Application text cannot forge a completion."""
    if len(wire) == 1 and 65 <= wire[0] < 65 + len(ROOT_ERRORS) and code == 1 + 2 * wire[0]:
        raise RootRejected(ROOT_ERRORS[wire[0] - 65])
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


def boot(work, loader, supervisor, initrd, *, expanded=None):
    """Same unmodified boot manager, Type 1 entry and initrd as the Linux control."""
    return _guest(work, loader, supervisor, initrd, _bls, expanded)


def boot_display(work, loader, supervisor, initrd, *, expanded, keys, expected_bar=0x80000000):
    """Use a real virtual framebuffer and independently measure its visible pixels."""
    def video(d, image, payload):
        _bls(d, image, payload, display=True)
    return _guest(work, loader, supervisor, initrd, video, expanded, keys=keys,
                  expected_bar=expected_bar)


def disk_boot(work, loader, supervisor, initrd, *, expanded=None, topology=None):
    """No vendor RAM disk. Exercise the same loader on a bare Btrfs fixture."""
    return _guest(work, loader, supervisor, initrd, media, expanded, topology=topology)


def _root(work, loader, supervisor, tree, nvme, resident):
    def disk(d, image, archive):
        require(archive == tree.archive, 'unexpected disk commitment')
        tree.populate(d, image)
    return _guest(work, loader, supervisor, tree.archive, disk, None,
                  virtio=not nvme, resident=resident)


def boot_root(work, loader, supervisor, tree, *, nvme=False):
    """Short disk probes must still deliver a terminal frame and matching debug exit."""
    return _root(work, loader, supervisor, tree, nvme, False)


def observe_root(work, loader, supervisor, tree, *, nvme=False):
    """Stop only our own resident VM after the service receipt, never invent an exit code."""
    return _root(work, loader, supervisor, tree, nvme, True)


def writable_control(work, loader, supervisor, tree):
    """Demand the loader's exact refusal of an otherwise valid UUID rw request."""
    require(tree.selector is not None, 'writable control needs a UUID')

    def disk(d, image, archive):
        require(archive == tree.archive, 'unexpected disk commitment')
        tree.populate(d, image, reject_rw=True)

    try:
        _guest(work, loader, supervisor, tree.archive, disk, None)
    except RootRejected as rejection:
        if rejection.reason != 'direct root options':
            raise
        return rejection.reason
    raise RuntimeError('loader failed to refuse the writable root request')


def require_unsupported(serial, wire):
    """Direct fallback only. Match the entire OVMF transcript for our NVMe fixture."""
    require(wire == b'', 'unexpected guest output during EFI rejection')
    receipt = re.fullmatch(
        rb'(?:\x1b\[[0-9;=]*[HJhtm])*'
        rb'BdsDxe: loading (Boot[0-9A-F]{4} "UEFI QEMU NVMe Ctrl FORMTCG 1" from '
        rb'PciRoot\(0x0\)/Pci\(0x5,0x0\)/NVMe\(0x1,00(?:-00){7}\))\r?\n'
        rb'BdsDxe: starting \1\r?\n'
        rb'BdsDxe: failed to start \1: Unsupported\r?\n'
        rb'BdsDxe: No bootable option or device was found\.\r?\n'
        rb'(?:BdsDxe: Press any key to enter the Boot Manager Menu\.\r?\n)?', serial)
    require(receipt, f'expected a single OVMF NVMe Unsupported return: {serial[-512:]!r}')


def _qemu(*, virtio=False, withhold_identity=False, board=None):
    # The rejection control is also TCG, never KVM. Its serial receipt is
    # consumed directly, separately from the ordinary positive run's files.
    require(type(virtio) is bool and type(withhold_identity) is bool and
            (board is None or type(board) is str and board in ('no-keyboard', 'duplicate-madt')) and
            sum((virtio, withhold_identity, board is not None)) <= 1,
            'expected one direct EFI challenge')
    negative = withhold_identity or board is not None
    cpu = 'max,tcg-cpuid=off' if withhold_identity else 'max'
    machine = 'q35,i8042=off' if board == 'no-keyboard' else 'q35'
    extra = ()
    if board == 'duplicate-madt':
        extra = ('-acpitable', 'sig=APIC,rev=3,oem_id=FORM,oem_table_id=CONTROL,data=second.dat')
    receipt = 'rejected' if withhold_identity else board
    return ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
            '-machine', machine, '-accel', 'tcg,thread=single', '-cpu', cpu, '-m', '1536',
            '-smp', '1', '-bios', _OVMF, '-display', 'none', '-nic', 'none', '-monitor', 'none',
            '-serial', 'stdio' if negative else 'file:serial',
            '-debugcon', 'file:' + receipt if negative else 'file:wire',
            '-device', 'isa-debug-exit,iobase=0xf4,iosize=4', *(VIRTIO if virtio else NVME), *extra]


def _reject_hardware(d, board=None):
    # OVMF waits for keyboard input after a failed boot. Wait for its
    # actual return status, not a timeout or an unsuccessful QEMU exit.
    serial = bytearray()
    deadline = time.monotonic() + 90
    command = _qemu(withhold_identity=board is None, board=board)
    rejected = d / ('rejected' if board is None else board)
    require(not rejected.exists(), 'reused EFI receipt')
    with subprocess.Popen(command, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': str(d)},
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as child:
        try:
            with selectors.DefaultSelector() as selector:
                selector.register(child.stdout, selectors.EVENT_READ)
                while (left := deadline - time.monotonic()) > 0 and selector.select(left):
                    chunk = os.read(child.stdout.fileno(), 4096)
                    if not chunk:
                        break
                    serial.extend(chunk)
                    require(len(serial) <= 8192, 'excess OVMF rejection output')
                    if serial.endswith((b'Boot Manager Menu.\r\n', b'Boot Manager Menu.\n')):
                        break
        finally:
            child.terminate()
            try:
                child.wait(timeout=2)
            except subprocess.TimeoutExpired:
                child.kill()
    with rejected.open('rb') as stream:
        require_unsupported(bytes(serial), stream.read(1))


def identity_control(work, loader, supervisor, initrd, *, expanded):
    """Each negative changes one hardware property; require the positive on the same medium."""
    def direct(d, image, archive):
        media(d, image, archive)
        _reject_hardware(d)
        _reject_hardware(d, 'no-keyboard')
        # QEMU supplies the header and checksum of a second APIC table.
        # PCAT_COMPAT and one enabled local APIC: neither entry is a veto
        # by itself, but two MADTs cannot identify one interrupt platform.
        with (d / 'second.dat').open('xb') as table:
            table.write(pack('<IIBBBBI', 0xfee00000, 1, 0, 8, 0, 0, 1))
        _reject_hardware(d, 'duplicate-madt')
    return _guest(work, loader, supervisor, initrd, direct, expanded)


def _guest(work, loader, supervisor, initrd, volume, expanded, *, virtio=False, keys=None,
           resident=False, expected_bar=0x80000000, topology=None):
    display = keys is not None
    cmd = _qemu(virtio=virtio)
    if topology is not None:
        require(volume is media and not (display or virtio or resident), 'expected bare NVMe boot')
        cmd = nvme_topology.reroute(cmd, topology)
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        d = Path(tmp)
        image = application(d, loader, supervisor, initrd, expanded=expanded)
        volume(d, image, initrd)
        # A read-only namespace causes controller I/O errors during firmware
        # discovery. QEMU's upper layer is disposable, as is the GPT below it.
        # Synchronous PRP reads up to 64 KiB plus a complete file digest under
        # TCG. Bound wall time as well as the separate guest polling budget.
        size = len(initrd) + (0 if expanded is None else len(expanded))
        seconds = min(600, 90 + size // (128 << 10))
        if resident:
            require(not display and expanded is None, 'expected an ordinary disk boot')
            observed = live_console.collect(d, cmd, seconds)
        elif display:
            code, screen = scanout.run(d, cmd, seconds, linux=False, keys=keys,
                                       expected_bar=expected_bar)
        else:
            result = subprocess.run(cmd, cwd=d, env={'LC_ALL': 'C', 'TMPDIR': tmp},
                                    stdin=subprocess.DEVNULL, capture_output=True, timeout=seconds)
            require(not result.stderr, f'QEMU: {result.stderr[-512:]!r}')
            code = result.returncode
        if topology is None:
            serial = (d / 'serial').read_bytes()
        else:
            with (d / 'serial').open('rb') as f:
                serial = f.read(8193)
            nvme_topology.verify(serial, topology)
        device = b'/Pci(0x5,0x0)' if virtio else b'/NVMe('
        require(b'BdsDxe: starting Boot' in serial and device in serial and
                b'Exception' not in serial and b'failed to' not in serial,
                f'OVMF did not start from the EFI volume: {serial[-512:]!r}')
        if resident:
            return observed
        with (d / 'wire').open('rb') as stream:
            wire = stream.read((4 << 20) + 1)
        require(len(wire) <= 4 << 20, 'guest output limit exceeded')
        result = decode(wire, code)
        if display:
            return (*result, screen)
        return result
