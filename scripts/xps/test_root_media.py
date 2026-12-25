"""Real EFI rejection tests on disposable media. Run as a script to build and boot."""
import os
from pathlib import Path
from struct import pack_into
import tempfile
from unittest.mock import patch
from zlib import crc32

if __package__:
    from . import compare, efi_guest, guest_build, linux_control
else:
    import compare, efi_guest, guest_build, linux_control


def challenge(work, loader, flat, initrd):
    """Use the very same admitted loader and supervisor on all four faulty disks."""
    media = efi_guest.media
    run = efi_guest.run

    def without_file(d, *args, **kwargs):
        # Format the same filesystem with a missing /initrd directory entry.
        if args[0] == 'mkfs.btrfs':
            (d / 'root/initrd').rename(d / 'root/other')
        return run(d, *args, **kwargs)

    def corrupt(d, image, data):
        if data != initrd:
            raise AssertionError('archive changed before media construction')
        if stage == 'file':
            with patch.object(efi_guest, 'run', without_file):
                media(d, image, data)
            return
        if stage == 'digest':
            # Correct size and valid Btrfs checksums, wrong file. Change the
            # last byte so a successful prefix comparison is insufficient.
            data = data[:-1] + bytes([data[-1] ^ 1])
        media(d, image, data)
        with (d / 'nvme.raw').open('r+b') as disk:
            if stage == 'GPT':
                # Backup header is otherwise valid. Its GUID disagrees with
                # the primary, so using the first working copy would be wrong.
                disk.seek(-512, 2)
                sector = bytearray(disk.read(512))
                sector[56] ^= 1
                pack_into('<I', sector, 16, 0)
                pack_into('<I', sector, 16, crc32(sector[:92]))
                disk.seek(-512, 2)
                disk.write(sector)
            elif stage == 'Btrfs':
                # Break the primary superblock's checksum, not the GPT or ESP.
                disk.seek(-efi_guest.ROOT_BYTES - (1 << 20) + 65536, 2)
                b = disk.read(1)
                disk.seek(-1, 1)
                disk.write(bytes([b[0] ^ 1]))

    for stage in ('GPT', 'Btrfs', 'file', 'digest'):
        with patch.object(efi_guest, 'media', corrupt):
            try:
                efi_guest.disk_boot(work, loader, flat, initrd)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: ' + stage:
                    raise
            else:
                raise AssertionError('entered the supervisor with a bad ' + stage)
        print('Rejected before supervisor:', stage, flush=True)


def firmware_challenge(work, loader, flat, initrd):
    """Keep the PE, entry and supervisor fixed. Mutate only the ESP RAM disk."""
    write = efi_guest.populate

    def corrupt(d, image, data):
        if data != initrd:
            raise AssertionError('RAM disk changed before boot manager')
        write(d, image, replacement)

    for stage, replacement in [('Linux EFI RAM disk protocol', initrd[:-4]),
                               ('digest', initrd[:-1] + bytes([initrd[-1] ^ 1]))]:
        with patch.object(efi_guest, 'populate', corrupt):
            try:
                efi_guest.boot(work, loader, flat, initrd)
            except ValueError as exc:
                if str(exc) != 'Form root rejected: ' + stage:
                    raise
            else:
                raise AssertionError('booted with a mismatched ' + stage)
        print('Rejected boot manager delivery:', stage, flush=True)


def compressed_challenge(work, loader, flat, archive, receipt):
    """Carrier digest is correct in every case. Require the decoder and second receipt."""
    frame = linux_control.zstd(work, archive)
    for boot in (efi_guest.boot, efi_guest.disk_boot):
        if boot(work, loader, flat, frame, expanded=archive)[:2] != receipt:
            raise AssertionError('different guest output after Zstandard expansion')
    if not frame[4] & 4:
        raise AssertionError('fixture must have a content checksum')

    def wrong(data):
        return data[:-1] + bytes([data[-1] ^ 1])

    for carrier, plain, reason in (
            (frame[:-1], archive, 'Zstandard frame'),
            (wrong(frame), archive, 'Zstandard frame'),
            (frame + frame, archive, 'Zstandard frame'),
            (frame[:4] + bytes([frame[4] | 8]) + frame[5:], archive, 'Zstandard frame'),
            (frame, archive[:-1], 'Zstandard frame'),
            (frame, wrong(archive), 'expanded digest')):
        try:
            efi_guest.boot(work, loader, flat, carrier, expanded=plain)
        except ValueError as exc:
            if str(exc) != 'Form root rejected: ' + reason:
                raise
        else:
            raise AssertionError('accepted invalid ' + reason)
        print('Rejected before publication:', reason, flush=True)


def early_challenge(work, loader, flat, archive, receipt):
    """The first member is uncompressed. Only a real trailer starts the frame."""
    joined, output = linux_control.early_frame(work, archive)
    member, cut = linux_control._early()
    for boot in (efi_guest.boot, efi_guest.disk_boot):
        if boot(work, loader, flat, joined, expanded=output)[:2] != receipt:
            raise AssertionError('different guest output with the early archive')
    # Correct carrier digest even for these malformed boundaries. Reject
    # them in the loader, not on a downstream user-space parse error.
    for carrier, expanded, reason in (
            (joined[:54] + b'ffffffff' + joined[62:], output, 'Zstandard frame'),
            (joined[:cut+121] + b'!' + joined[cut+122:], output, 'Zstandard frame'),
            (joined[:len(member)+3], output, 'Zstandard frame'),
            (joined, output[:cut], 'Zstandard frame'),
            (joined, b'!' + output[1:], 'expanded digest')):
        try:
            efi_guest.boot(work, loader, flat, carrier, expanded=expanded)
        except ValueError as exc:
            if str(exc) != 'Form root rejected: ' + reason:
                raise
        else:
            raise AssertionError('accepted invalid early archive: ' + reason)
        print('Rejected early archive:', reason, flush=True)


def main():
    os.nice(19)
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        work = Path(tmp).resolve()
        pkg = guest_build.kernel_build(work)
        loader, flat, cases = compare._inputs(work, pkg)
        files, parse = cases['mounts']
        initrd = linux_control.newc(files)
        status, out, _, _ = efi_guest.disk_boot(work, loader, flat, initrd)
        receipt = parse(out)
        if status or receipt.get('pid') != 1 or receipt.get('uid') != 0:
            raise AssertionError('healthy image did not start the PID 1 client')
        if efi_guest.boot(work, loader, flat, initrd)[:2] != (status, out):
            raise AssertionError('different boot manager and bare disk results')
        compressed_challenge(work, loader, flat, initrd, (status, out))
        early_challenge(work, loader, flat, initrd, (status, out))
        firmware_challenge(work, loader, flat, initrd)
        challenge(work, loader, flat, initrd)


if __name__ == '__main__':
    main()
