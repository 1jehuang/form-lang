"""Package the already checked resident into an uninstalled development ISO."""
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import machine

ISO = machine.IMAGE.with_suffix('.iso')
CONFIG = b'multiboot /boot/resident.elf\nboot\n'


def _run(work, *args):
    # Bound GRUB's helper processes as well as the top-level tool. Keep all
    # private staging (including grub-mkrescue's temporary tree) in work.
    env = dict(PATH=os.environ['PATH'], HOME=str(work), TMPDIR=str(work),
               LC_ALL='C', TZ='UTC', SOURCE_DATE_EPOCH='1704067200')
    result = subprocess.run(['timeout', '-k', '2s', '30s', *args], cwd=work, env=env,
                            stdin=subprocess.DEVNULL, capture_output=True, timeout=35)
    if result.returncode:
        raise RuntimeError(f'{args[0]} failed ({result.returncode}): '
                           + result.stderr[-2048:].decode(errors='replace'))
    return result.stdout


def _resident():
    # Same pinned size and digest as the service. Never hand a loader tool
    # the source path, relink the guest or regenerate the witness.
    fd = machine.sealed(machine.IMAGE)
    try:
        return os.pread(fd, os.fstat(fd).st_size, 0)
    finally:
        os.close(fd)


def _package(work, elf):
    boot = work / 'tree/boot'
    (boot / 'grub').mkdir(parents=True)
    (boot / 'resident.elf').write_bytes(elf)
    (boot / 'grub/grub.cfg').write_bytes(CONFIG)

    # The automatic dual-platform rescue embeds a wall-clock .uuid name
    # and a random FAT serial. Build only the EFI loader explicitly instead.
    # Both platforms use the same grub.cfg and the single ELF on the CD.
    (work / 'efi.cfg').write_bytes(b'search --file --set=root /boot/resident.elf\n'
                                   b'set prefix=($root)/boot/grub\n')
    _run(work, 'grub-mkimage', '-O', 'x86_64-efi', '-p', '/boot/grub', '-c', 'efi.cfg',
         '-o', 'BOOTX64.EFI', 'normal', 'iso9660', 'search', 'search_fs_file', 'multiboot')
    fat = boot / 'efi.img'
    _run(work, 'mformat', '-i', fat, '-N', '0x464F524D', '-f', '1440', '-C', '::')
    _run(work, 'mmd', '-i', fat, '::/EFI', '::/EFI/BOOT')
    _run(work, 'mcopy', '-i', fat, 'BOOTX64.EFI', '::/EFI/BOOT/')
    iso = work / 'resident.iso'
    _run(work, 'grub-mkrescue', '-d', '/usr/lib/grub/i386-pc', '--locales=', '--themes=',
         '--fonts=', '--install-modules=multiboot normal iso9660', '-o', iso, 'tree',
         '-V', 'FORMRESIDENT', '-uid', '0', '-gid', '0', '--modification-date=2024010100000000',
         '--set_all_file_dates', '2024010100000000', '--efi-boot', 'boot/efi.img')
    return iso


def _verify(work, iso, elf):
    extracted = work / 'extracted.elf'
    cfg = work / 'extracted.cfg'
    catalog = _run(work, 'xorriso', '-no_rc', '-indev', iso, '-report_el_torito', 'plain',
                   '-osirrox', 'on', '-extract', '/boot/resident.elf', extracted,
                   '-extract', '/boot/grub/grub.cfg', cfg)
    entries = re.findall(rb'^El Torito boot img\s*:\s*\d+\s+(\S+)\s+y\s+none\s', catalog, re.M)
    if entries != [b'BIOS', b'UEFI']:
        raise RuntimeError('expected bootable BIOS and UEFI El Torito entries')
    if extracted.read_bytes() != elf or cfg.read_bytes() != CONFIG:
        raise RuntimeError('extracted resident or GRUB configuration differs')
    _run(work, 'grub-file', '--is-x86-multiboot', extracted)
    headers = _run(work, 'readelf', '-Wl', extracted)
    if (b'Entry point 0x100010\n' not in headers or headers.count(b'  LOAD ') != 4
            or _run(work, 'nm', '-u', extracted)):
        raise RuntimeError('unexpected resident entry, load segments or undefined symbols')


def build():
    """Publish only a verified image and return the exact bytes for boot tests."""
    elf = _resident()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR', ISO.parent)) as tmp:
        work = Path(tmp).resolve()
        iso = _package(work, elf)
        _verify(work, iso, elf)
        data = iso.read_bytes()
    if _resident() != elf:
        raise RuntimeError('resident changed while packaging')
    # Stage the final rename on the destination filesystem even when scratch
    # is on a different one. A failed check leaves any prior output intact.
    with tempfile.TemporaryDirectory(dir=ISO.parent) as tmp:
        staged = Path(tmp) / ISO.name
        staged.write_bytes(data)
        staged.replace(ISO)
    return data


if __name__ == '__main__':
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 -B scripts/kernel/media.py')
    image = build()
    print(f'PASS: {ISO.relative_to(machine.ROOT)} ({len(image)} bytes, BIOS + UEFI) '
          f'SHA-256 {hashlib.sha256(image).hexdigest()}')
    print(f'Extracted Multiboot resident matches {machine.SHA256}')
