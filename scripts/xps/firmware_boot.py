"""Only disposable media. Keep the laptop and its NVRAM out of the test."""
from hashlib import sha256
import os
from pathlib import Path
import re
import selectors
import subprocess as sp
from struct import pack_into
import time
from zlib import crc32

if __package__:
    from .efi_kernel import require
    from .guest_build import run
    from .workbench import IMAGE
else:
    from efi_kernel import require
    from guest_build import run
    from workbench import IMAGE

OVMF = '/usr/share/edk2/x64/OVMF.4m.fd'
READY = b'Firmware console ready'
MENU = re.compile(rb'BdsDxe: starting Boot[0-9A-Fa-f]{4} "BootManagerMenuApp"')


def disk(block, fault):
    """Nonbootable namespace: two partitions, including a hole in the array."""
    require(block in (512, 4096) and fault in ('none', 'header', 'entries'), 'bad fixture')
    data = bytearray(16 << 20)
    total = len(data) // block
    span = 16384 // block
    table = bytearray(16384)
    for slot, start, size in ((0, 256, 111), (126, 2048, 955)):
        pack_into('<16s16sQQ', table, slot * 128, b'Form test type!!', bytes([slot+1])*16,
                  start, start+size-1)
    data[446+4] = 0xee
    pack_into('<II', data, 446+8, 1, total-1)
    data[510:512] = b'\x55\xaa'
    for own, peer, entries in ((1, total-1, 2), (total-1, 1, total-1-span)):
        here = own * block
        pack_into('<8s4I4Q16sQ3I', data, here, b'EFI PART', 65536, 92, 0, 0, own, peer, 2+span,
                  total-2-span, b'Form test disk!!', entries, 128, 128, crc32(table))
        pack_into('<I', data, here+16, crc32(data[here:here+92]))
        data[entries*block:entries*block+len(table)] = table
    if fault == 'header':
        data[block+16] ^= 1
    if fault == 'entries':
        data[block*2+51] ^= 1
    return data


def media(d, image):
    """Create only a fresh regular FAT file, never an ESP or NVRAM entry."""
    with (d / 'probe.fat').open('xb') as f:
        # Round up only for the self-contained Arch system with its userland.
        require(0 < len(image) <= 516 << 20, 'invalid firmware image size')
        needed = (len(image) + (1 << 20) - 1) >> 20
        f.truncate((32 if needed <= 30 else max(80, needed + 16)) << 20)
    run(d, 'mformat', '-i', 'probe.fat', '-v', 'FORMPROBE', '::')
    run(d, 'mmd', '-i', 'probe.fat', '::/EFI', '::/EFI/BOOT')
    fallback = '::/EFI/BOOT/BOOTX64.EFI'
    run(d, 'mcopy', '-i', 'probe.fat', 'Probe.efi', fallback)
    require(run(d, 'mtype', '-i', 'probe.fat', fallback) == image, 'FAT readback drift')


def exercise(d, image, cores, block, fault):
    require(cores in (1, 4) and block in (0, 512, 4096), 'unexpected hardware profile')
    d.mkdir()
    (d / 'Probe.efi').write_bytes(image)
    media(d, image)
    fat = d / 'probe.fat'
    before = sha256(fat.read_bytes()).digest()
    cmd = ['/usr/bin/qemu-system-x86_64', '-no-user-config', '-nodefaults', '-no-reboot',
           '-machine', 'q35', '-accel', 'tcg,thread=multi', '-cpu', 'max,tcg-cpuid=off',
           '-m', '512', '-smp', str(cores), '-bios', OVMF, '-display', 'none', '-nic', 'none',
           '-serial', 'stdio', '-monitor', 'none', '-device', 'VGA',
           '-drive', 'file=probe.fat,format=raw,if=none,id=probe,readonly=on',
           '-device', 'virtio-blk-pci,drive=probe,bootindex=1']
    if block:
        contents = disk(block, fault)
        (d / 'scratch.raw').write_bytes(contents)
        cmd.extend(['-drive', 'file=scratch.raw,format=raw,if=none,id=unit,readonly=on',
                    '-device', 'nvme,serial=form-test,drive=unit,logical_block_size=' + str(block) +
                    ',physical_block_size=' + str(block)])
    tape = bytearray()
    sent = False
    env = {'HOME': str(d), 'TMPDIR': str(d), 'LC_ALL': 'C', 'PATH': '/usr/bin:/bin'}
    with sp.Popen(cmd, cwd=d, env=env, stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.STDOUT) as proc:
        try:
            with selectors.DefaultSelector() as events:
                events.register(proc.stdout, selectors.EVENT_READ)
                deadline = time.monotonic() + 45
                while not MENU.search(tape) and len(tape) < 65536:
                    left = deadline - time.monotonic()
                    if left <= 0 or not events.select(left):
                        break
                    part = os.read(proc.stdout.fileno(), 4096)
                    if not part:
                        break
                    tape.extend(part)
                    if not sent and READY in tape:
                        proc.stdin.write(b'pvcdq')
                        proc.stdin.flush()
                        sent = True
        finally:
            proc.terminate()
            try:
                proc.wait(3)
            except sp.TimeoutExpired:
                proc.kill()
                proc.wait()
    require(sha256(fat.read_bytes()).digest() == before and
            (not block or (d / 'scratch.raw').read_bytes() == contents), 'changed test media')
    return bytes(tape)


def receipt(tape, cores, block, fault):
    """Match the whole application transcript, including the second fresh read."""
    title = b'Form Workbench / UEFI x64'
    stage = 0 if not block else {'none': 8, 'header': 5, 'entries': 7}[fault]
    cpu = f'CPUs online: {cores}'
    video = [f'Workers rendered: {cores}', 'Graphics readback: 1']
    report = [f'NVMe read stage: {stage}']
    listing = ['No verified partition table']
    if block:
        report += [f'Block size: {block}', f'Namespace blocks: {(16 << 20) // block}']
    if stage == 8:
        report += ['GPT entries in use: 2']
        listing = ['Partition slot: 1', 'First block: 256', 'Blocks: 111',
                   'Partition slot: 127', 'First block: 2048', 'Blocks: 955', report[-1]]
    lines = [title.decode(), 'Read-only NVMe | no disk or boot-variable writes', cpu, *report,
             *video, '[D]isk [P]artitions [V]ideo [C]PUs [Q]uit', READY.decode(),
             *listing, *video, cpu, *report, 'Return to firmware', '']
    expected = '\r\n'.join(lines).encode()
    start = tape.find(expected)
    require(start >= 0 and tape.count(title) == 1 and tape.count(READY) == 1 and
            tape.count(b'Return to firmware') == 1 and MENU.search(tape, start + len(expected)) and
            not any(x in tape for x in [b'Exception', b'failed to start', b'ASSERT']),
            f'incomplete or different firmware receipt: {tape[-1200:]!r}')
    return dict(cpus=cores, sector=block, fault=fault, stage=stage,
                transcript_sha256=sha256(expected).hexdigest())


def check(directory):
    """The comparison builds one PE and a guest vector caller from the same ELF."""
    image = (directory / 'boot.efi').read_bytes()
    require(sha256(image).hexdigest() == IMAGE, 'changed workbench image')
    firmware = Path(OVMF).read_bytes()
    tests = []
    for cpus, sector, fault in ((4, 512, 'none'), (1, 4096, 'none'), (1, 0, 'none'),
                                (1, 512, 'header'), (1, 4096, 'entries')):
        d = directory / f'ovmf-{cpus}-{sector}-{fault}'
        tape = exercise(d, image, cpus, sector, fault)
        tests.append(receipt(tape, cpus, sector, fault))
    require(Path(OVMF).read_bytes() == firmware and (directory / 'boot.efi').read_bytes() == image,
            'firmware or workbench changed during boot')
    return dict(image_sha256=IMAGE, ovmf_sha256=sha256(firmware).hexdigest(),
                environment='disposable OVMF, TCG identity withheld; no hardware claim', tests=tests)
