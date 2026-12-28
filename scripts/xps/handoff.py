"""Build a checked Form x64 kernel with a RAM console, NVMe reads and HDA diagnostic."""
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
PROFILE = '8728c792a8816b62b8c2a3cbf709b48373e143d6c145effaa09d46891fcc912c'
IMAGE = '9a7d7f65badb4f28b59ab73b00991374400a2d38f9267df4fc1ac465667cba9e'
LINKED = 5052
RX_SIZE = 75346
RAW_SIZE = 229
ADAPTER = '0cd689a9f42cdc9abc58bc43f7708c376ab28a0224dc9d39f3382963b7c569ce'
CODE = 'c07361934cb6b3ff15e21f8893414fc89fd8f011c52bf98655da3ae209f1cf54'
MODULES = ('NativeEntry', 'CoreMap', 'NvmIdentify', 'AcpiMap', 'MpRoster',
           'FrameTile', 'NvmPacket', 'GptRead', 'DeskText',
           'DeskNvm', 'DeskParts', 'DeskCpu', 'DeskRun',
           'HandoffMap', 'HandoffVideo', 'HandoffText',
           'PointerAxis', 'ConsoleKey', 'LegacyGate', 'PanelInk',
           'PanelNote', 'PciRegion', 'PciPolicy', 'PciWindow',
           'NvmReset', 'NvmStop', 'NvmAdmin', 'NvmDoor', 'NvmIo',
           'HdaReset', 'HdaLine', 'HdaSamples', 'HdaPcm',
           'HdaStream', 'HdaRings', 'HdaRoute', 'BoardTime',
           'BoardIndex', 'BoardBar', 'BoardBind', 'BoardOwn',
           'NvmStart', 'NvmTransport', 'NvmOpen', 'NvmMedia',
           'NvmClose', 'AudioPort', 'AudioRing', 'AudioStream',
           'AudioPlay', 'AudioDevice', 'NativeExit',
           'NativePointer', 'MousePort', 'MouseSelect', 'MousePacket',
           'NativePanel', 'NativeNote',
           'NativePaint', 'NativeLoop', 'NativePrompt',
           'NativeMain',)
REUSED = ('NvmAdmin', 'NvmDoor', 'NvmIo', 'HdaPcm', 'HdaStream', 'HdaRings',
           'HdaRoute',)
DEPS = ('XpsWords', 'SleepLayout', 'DeskLayout', *(m + 'Plan' for m in MODULES[1:]))
MESSAGES = (
    b'Form Native / UEFI x64',
    b'CPUs online: ',
    b'Workers rendered: ',
    b'FADT advertises 8042: ',
    b'Block size: ',
    b'Namespace blocks: ',
    b'GPT entries in use: ',
    b'NVMe read stage: ',
    b'[P]review [N]ative [D]isk [A]udio [Q]uit. Timeout cancels.',
    b'Return to firmware',
    b'Partition slot: ',
    b'First block: ',
    b'Blocks: ',
    b'No verified partition table',
    b'RAM only | no disk writes | no boot-variable writes',
    b'Enter to leave UEFI. No return until power off. Q cancels.',
    b'FORM / NATIVE',
    b'FORM / PREVIEW',
    b'1  SYSTEM',
    b'2  STORAGE',
    b'3  NOTES',
    b'X64',
    b'PREBOOT WORKERS',
    b'FREE KIB AT EXIT',
    b'SCREEN WIDTH',
    b'SCREEN HEIGHT',
    b'8042 ADVERTISED',
    b'NVME READ STAGE',
    b'UEFI SNAPSHOT',
    b'BLOCK BYTES',
    b'LBA COUNT',
    b'GPT SLOT',
    b'FIRST BLOCK',
    b'LAST BLOCK',
    b'UNUSED OR OUT OF RANGE',
    b'NO CHECKED PRIMARY GPT',
    b'LEFT / RIGHT  CHANGE SLOT',
    b'VOLATILE TEXT / ESC BACK',
    b'1 2 3  SWITCH   ESC  HOME          Q  HALT',
    b'N  NATIVE    Q  RETURN    1 2 3  PREVIEW',
    b'RETURN TO FIRMWARE OR PRESS N TO CONTINUE',
    b'CONTROLLER NOT ADVERTISED / HALTED',
    b'HALTED / POWER OFF TO RESTART',
    b'HALTED',
    b'KEYBOARD POLLED',
    b'X64 / VOLATILE',
    b'HANDOFF / NO RETURN',
    b'ENTER  LEAVE UEFI              Q  CANCEL',
    b'ENTER  RESET NVME AND READ     Q  CANCEL',
    b'PCI NVME READ STAGE',
    b'ENTER  RUN HDA OUTPUT TEST     Q  CANCEL',
    b'PCI HDA OUTPUT STAGE',
    b'KEYS + MOUSE',
    b'PREV',
    b'NEXT',
)
LABELS = b''.join(s.ljust(64, b'\0') for s in MESSAGES)


def stage(root, work):
    """Only change the implementing contract of shared units, not their bodies or plans."""
    src = work / 'src'
    src.mkdir()
    for module in ('NativeBoot', *MODULES, *DEPS):
        path = root / 'scripts/xps' / (module + '.form')
        efi.require(path.is_file() and not path.is_symlink(), f'bad native input: {module}')
        data = path.read_bytes()
        if module in MODULES[1:13] or module in REUSED:
            shared = ('CoreMap', 'NvmIdentify', *REUSED)
            profile = b'XpsIo' if module in shared else b'DeskFirmware'
            header = b'\nsystem implements ' + profile + b'\n'
            efi.require(data.count(header) == 1, 'different shared firmware procedure')
            data = data.replace(header, b'\nsystem implements NativeBoot\n')
        (src / path.name).write_bytes(data)
    return src


def link(root, work):
    src = stage(HERE.parents[1], work)
    (work / 'payload.bin').write_bytes(LABELS)
    return efi._link(root, work, src, 'NativeBoot', PROFILE, MODULES, DEPS, LINKED, efi.DATA)


def checked_text(elf):
    efi.require(elf[:6] == b'\x7fELF\x02\x01' and len(elf) >= 0x14008 + len(LABELS) and
                unpack_from('<QQ', elf, 24) == (0x401000, 64) and
                unpack_from('<II6Q', elf, 120) ==
                (1, 5, 4096, 0x401000, 0x401000, RX_SIZE, RX_SIZE, 4096) and
                unpack_from('<II6Q', elf, 176) ==
                (1, 4, 0x14000, 0x414000, 0x414000, 3528, 3528, 4096), 'wrong native twin')
    text = elf[4096:4096+RX_SIZE]
    efi.require(efi.digest(text[:RAW_SIZE]) == ADAPTER and efi.digest(text) == CODE,
                'wrong native RX bytes')
    efi.require(efi.digest(LABELS) ==
                'a48c34fd965e726aedb776fe9ab0f10c590fbdc480a8e2cfa6e6ed5e31195cdf' and
                unpack_from('<Q', elf, 0x14000) == (0x414008,) and
                elf[0x14008:0x14008+len(LABELS)] == LABELS, 'wrong messages or relocation')
    return text


def application(root, work):
    elf, asm = link(root, work)
    text = checked_text(elf)
    image = efi._coff(work, asm, LABELS)
    efi._check_pe(image, text, LABELS, RX_SIZE, RAW_SIZE, ADAPTER)
    efi.require(efi.digest(image) == IMAGE, 'unexpected native PE')
    return image


VECTORS = dict.fromkeys(('HandoffMap', 'HandoffVideo', 'HandoffText', 'PointerAxis',
                         'ConsoleKey', 'MousePacket', 'LegacyGate', 'PanelInk', 'PanelNote',
                         'PciRegion', 'PciPolicy', 'PciWindow', 'NvmReset', 'NvmStop', 'HdaReset', 'HdaLine', 'HdaSamples'), 0)


def observer(root, work):
    """One admission: PE for firmware, memory procedures for the Linux/Form pair."""
    image = application(root, work)
    elf = (work / 'boot.elf').read_bytes()
    text = checked_text(elf)
    efi.run(work, 'clang', '-target', 'x86_64-linux-gnu', '-O2', '-Wall', '-Wextra', '-Werror',
            '-fno-pie', '-nostdlib', '-ffreestanding', '-fno-stack-protector', '-fno-builtin',
            '-mno-sse', '-mno-mmx', '-mno-red-zone', '-c', HERE / 'native_vectors.c', '-o', 'vectors.o')
    exe = work / 'vectors.elf'
    efi.run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-e', 'runVectors',
            '-o', exe, 'boot.o', 'vectors.o')
    exe.chmod(0o600)
    data = exe.read_bytes()
    # The C test caller follows the firmware text. Text offset 15 is the sole
    # displacement affected by its size: the load of packageAddress.
    entry, = unpack_from('<Q', data, 24)
    ph = unpack_from('<II6Q', data, 120)
    ro = unpack_from('<II6Q', data, 176)
    code = data[4096:4096+RX_SIZE]
    efi.require(ph[:4] == (1, 5, 4096, 0x401000) and ph[5] == ph[6] and
                ph[3] + RX_SIZE <= entry < ph[3] + ph[5] and ro[:2] == (1, 4) and
                ph[3] + 19 + unpack_from('<i', code, 15)[0] == ro[3] and
                unpack_from('<Q', data, ro[2]) == (ro[3] + 8,) and
                data[ro[2]+8:ro[2]+8+len(LABELS)] == LABELS and
                code[:15] == text[:15] and code[19:] == text[19:] and
                (work / 'boot.efi').read_bytes() == image, 'different vector caller or code')
    return data


def publish(directory, image):
    """Expose a complete, new file or leave any pre-existing name alone."""
    efi.require(efi.digest(image) == IMAGE, 'refuse unapproved firmware')
    output = directory / 'FormNative.efi'
    with tempfile.NamedTemporaryFile(dir=directory, prefix='.handoff-') as tmp:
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
        raise SystemExit('usage: python3 -B scripts/xps/handoff.py')
    try:
        with tempfile.TemporaryDirectory(prefix='handoff-',
                                         dir=os.getenv('JCODE_SCRATCH_DIR')) as d:
            image = application(HERE.parents[1], Path(d).resolve())
        out = publish(Path.cwd(), image)
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        raise SystemExit(f'handoff: {exc}') from exc
    print(f'{IMAGE}  {out.name}')


if __name__ == '__main__':
    main()
