"""A returning Form x64 firmware application. No OS handoff or disk writes."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
from struct import unpack_from

if __package__:
    from . import efi_kernel as efi
else:
    import efi_kernel as efi

HERE = Path(__file__).resolve().parent
IMAGE = '5080864a7922e228115a937c19ab71dbb1abbcd379abf6f7676794b50eee6dc7'
PROFILE = 'c8a1969497b9dcfe14ae18bae6d2332be96a1ce9e7ad7549e785883c379e5a16'
LINKED = 1140
RX_SIZE = 17166
RAW_SIZE = 212
ADAPTER = '255012810304241a5d6e59fb6e5d0a1e62606e02cd8282d443288a32b30f685c'
CODE = 'aa2c80f0da106a44f762f4e5ebf5374dff0c88adbcced3b5f35f030bca6673d6'
MODULES = ('DeskEntry', 'CoreMap', 'NvmIdentify', 'AcpiMap', 'MpRoster', 'FrameTile',
           'NvmPacket', 'GptRead', 'DeskText', 'DeskNvm', 'DeskParts', 'DeskCpu',
           'DeskRun', 'DeskGop', 'DeskMain')
DEPS = ('XpsWords', 'SleepLayout', 'DeskLayout', *(m + 'Plan' for m in MODULES[1:]))
SHARED = ('CoreMap', 'NvmIdentify')
MESSAGES = (
    b'Form Workbench / UEFI x64',
    b'CPUs online: ',
    b'Workers rendered: ',
    b'Graphics readback: ',
    b'Block size: ',
    b'Namespace blocks: ',
    b'GPT entries in use: ',
    b'NVMe read stage: ',
    b'[D]isk [P]artitions [V]ideo [C]PUs [Q]uit',
    b'Return to firmware',
    b'Partition slot: ',
    b'First block: ',
    b'Blocks: ',
    b'No verified partition table',
    b'Read-only NVMe | no disk or boot-variable writes',
    b'Firmware console ready',
)
LABELS = b''.join(s.ljust(64, b'\0') for s in MESSAGES)


def stage(root, work):
    """Keep a single implementation and single plan for each shared unit."""
    src = work / 'src'
    src.mkdir()
    for module in ('DeskFirmware', *MODULES, *DEPS):
        path = root / 'scripts/xps' / (module + '.form')
        efi.require(path.is_file() and not path.is_symlink(), f'bad firmware input: {module}')
        data = path.read_bytes()
        if module in SHARED:
            header = b'\nsystem implements XpsIo\n'
            efi.require(data.count(header) == 1, 'different shared firmware procedure')
            data = data.replace(header, b'\nsystem implements DeskFirmware\n')
        (src / path.name).write_bytes(data)
    return src


def link(root, work):
    src = stage(HERE.parents[1], work)
    (work / 'payload.bin').write_bytes(LABELS)
    return efi._link(root, work, src, 'DeskFirmware', PROFILE, MODULES, DEPS, LINKED, efi.DATA)


def checked_text(elf):
    efi.require(elf[:6] == b'\x7fELF\x02\x01' and len(elf) >= 0x6008 + len(LABELS) and
                unpack_from('<QQ', elf, 24) == (0x401000, 64) and
                unpack_from('<II6Q', elf, 120) ==
                (1, 5, 4096, 0x401000, 0x401000, RX_SIZE, RX_SIZE, 4096) and
                unpack_from('<II6Q', elf, 176) ==
                (1, 4, 0x6000, 0x406000, 0x406000, 1032, 1032, 4096), 'wrong workbench twin')
    text = elf[4096:4096+RX_SIZE]
    efi.require(efi.digest(text[:RAW_SIZE]) == ADAPTER and efi.digest(text) == CODE,
                'wrong workbench RX bytes')
    efi.require(efi.digest(LABELS) ==
                '3646577384c3639ca991f1bfe381c49c431406e9643468df63873ee0b7b387b9' and
                unpack_from('<Q', elf, 0x6000) == (0x406008,) and
                elf[0x6008:0x6008+len(LABELS)] == LABELS, 'wrong messages or relocation')
    return text


def application(root, work):
    elf, asm = link(root, work)
    text = checked_text(elf)
    image = efi._coff(work, asm, LABELS)
    efi._check_pe(image, text, LABELS, RX_SIZE, RAW_SIZE, ADAPTER)
    efi.require(efi.digest(image) == IMAGE, 'unexpected returning PE')
    return image


VECTORS = dict.fromkeys(('AcpiMap', 'MpRoster', 'FrameTile', 'NvmPacket', 'GptRead'), 0)


def observer(root, work):
    """One admission: PE for firmware, memory procedures for the Linux/Form pair."""
    image = application(root, work)
    elf = (work / 'boot.elf').read_bytes()
    text = checked_text(elf)
    efi.run(work, 'clang', '-target', 'x86_64-linux-gnu', '-O2', '-Wall', '-Wextra', '-Werror',
            '-fno-pie', '-nostdlib', '-ffreestanding', '-fno-stack-protector', '-fno-builtin',
            '-mno-sse', '-mno-mmx', '-mno-red-zone', '-c', HERE / 'firmware_vectors.c', '-o', 'vectors.o')
    exe = work / 'vectors.elf'
    efi.run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-e', 'runVectors',
            '-o', exe, 'boot.o', 'vectors.o')
    exe.chmod(0o600)
    data = exe.read_bytes()
    # The C test caller follows the firmware text. RIP+12 is the sole
    # displacement affected by its size: the load of packageAddress.
    entry, = unpack_from('<Q', data, 24)
    ph = unpack_from('<II6Q', data, 120)
    ro = unpack_from('<II6Q', data, 176)
    code = data[4096:4096+RX_SIZE]
    efi.require(ph[:4] == (1, 5, 4096, 0x401000) and ph[5] == ph[6] and
                ph[3] + RX_SIZE <= entry < ph[3] + ph[5] and ro[:2] == (1, 4) and
                ph[3] + 16 + unpack_from('<i', code, 12)[0] == ro[3] and
                unpack_from('<Q', data, ro[2]) == (ro[3] + 8,) and
                data[ro[2]+8:ro[2]+8+len(LABELS)] == LABELS and
                code[:12] == text[:12] and code[16:] == text[16:] and
                (work / 'boot.efi').read_bytes() == image, 'different vector caller or code')
    return data


def publish(directory, image):
    """Expose a complete, new file or leave any pre-existing name alone."""
    efi.require(efi.digest(image) == IMAGE, 'refuse unapproved firmware')
    output = directory / 'FormWorkbench.efi'
    with tempfile.NamedTemporaryFile(dir=directory, prefix='.workbench-') as tmp:
        tmp.write(image)
        tmp.flush()
        os.fsync(tmp.fileno())
        tmp.seek(0)
        efi.require(tmp.read() == image, 'firmware output differs')
        # Atomic, unlike an exists check followed by rename or copy. No
        # destination symlinks, devices or previous builds are opened.
        os.link(tmp.name, output, follow_symlinks=False)
    return output


def main():
    if len(sys.argv) != 1:
        raise SystemExit('usage: python3 -B scripts/xps/workbench.py')
    try:
        with tempfile.TemporaryDirectory(prefix='workbench-',
                                         dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            image = application(HERE.parents[1], Path(d).resolve())
        out = publish(Path.cwd(), image)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(f'workbench: {exc}') from exc
    print(f'{IMAGE}  {out.name}')


if __name__ == '__main__':
    main()
