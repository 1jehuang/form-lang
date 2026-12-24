"""Construct an ephemeral x64 EFI guest from one checked Form build. No installer."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
from struct import pack, unpack_from

if __package__:
    from .guest_build import run
else:
    from guest_build import run

PROFILE = '4d3fbc8987ca052ccd7cc77d5227d8b1f97a7b60effaf6a51f7366fc782137ae'
MODULES = ('EfiEntry', 'EfiLoad')
# Hash the two ordered assembly files and the complete operation/effect
# report together, separated by NULs (none of the three parts are binary).
# The independently checked ELF, ABI relocation and PE links still apply.
WORK = {
    'EfiProfile': '343377b598f5f456c5ee6969abc0f8af20c5d54ea731047262674a51c499090f',
    'BootContract': 'dd9328b7ca5f6faf4d3a0489eb197fe090c53fb8b374e9bd147c15a88361304d',
    'MountContract': '4d189b3138416fcb6e65b70c67c4a99588955ba0ae163a26e73ddf81274633df',
}
# The compiler translates the five procedures, not the hand-written ABI.
# Pin the reviewed adapter *after* relocation, including its direct/RIP
# targets. 0x105d+0xfa3=0x2000 is the one pointer relocated by firmware.
ADAPTER = '5104669cb23de51cfb72e74cf1bdb07e72189e77796d6cc3969ca89ee3802bb6'
DATA = b'''
.section .rodata
.balign 8
.globl packageAddress
packageAddress: .quad packageStart
packageStart: .incbin "payload.bin"
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def _inputs(root):
    kernel = root / 'scripts/kernel'
    compiler = digest((root / 'form').read_bytes())
    require((root / 'bootstrap/form.sha256').read_text() in
            (compiler + '\n', compiler + '  form\n'), 'unexpected Form executable')
    profile = (kernel / 'EfiProfile.form').read_bytes()
    require(digest(profile) == PROFILE, 'review EFI architecture before building')
    # Share the normal publisher's evidence pin, including the quotation
    # adapter. Do not accept an old pre-built ELF or an arbitrary gate.
    q = kernel / 'machine'
    names = [p.name for pat in ('*.form', '*.awk', 'check.sh') for p in sorted(q.glob(pat))]
    evidence = digest(run(q, 'sha256sum', '--', *names))
    pins = re.findall(r'\$\{evidence%% \*\} == ([0-9a-f]{64})', (kernel / 'build.sh').read_text())
    require(pins == [evidence], 'missing or changed machine evidence')
    gate = digest((kernel / 'check-model.sh').read_bytes())
    require(re.findall(r'\$work == ([0-9a-f]{64})', (kernel / 'build.sh').read_text()) == [gate],
            'missing or changed work gate')
    return profile, compiler, evidence, gate


def _text(elf):
    # machine/check.sh also checks the ELF layout, every translated
    # instruction and the mapping back to the source declarations.
    require(len(elf) >= 0x2009 and elf[:6] == b'\x7fELF\x02\x01' and
            unpack_from('<QQ', elf, 24) == (0x401000, 64), 'wrong EFI twin')
    require(unpack_from('<II6Q', elf, 120) ==
            (1, 5, 4096, 0x401000, 0x401000, 2362, 2362, 4096), 'unexpected twin RX')
    text = elf[4096:4096+2362]
    require(digest(text[:296]) == ADAPTER, 'unreviewed EFI ABI or relocation')
    return text


def _work(contract, parts, report):
    require(len(parts) == 2 and all(parts) and report and
            not any(b'\0' in x for x in (*parts, report)) and
            digest(b'\0'.join((*parts, report))) == WORK[contract], 'wrong boot assembly or work')
    require(report.count(b'machine module=1 sha256=' + digest(parts[0]).encode() + b' effects=') == 1,
            'missing raw boot entry')


def _link(root, work, src, contract, pin, modules, dependencies, rows, tail=b''):
    inputs = _inputs(root)
    profile = (src / (contract + '.form')).read_bytes()
    require(digest(profile) == pin, f'unexpected {contract} profile')
    q = work / 'q'
    q.mkdir()
    shutil.copytree(root / 'scripts/kernel/machine', q / 'machine')
    for module in dependencies:
        shutil.copy(src / (module + '.form'), q)
    # Check both peers in one admission. Nothing is assembled until the
    # receipts and operation/traffic correspondence have passed on this set.
    kernel = root / 'scripts/kernel'
    run(root, 'bash', kernel / 'check-model.sh', '--preflight')
    out = work / 'checked'
    out.mkdir()
    results = run(work, root / 'form', '--assembly-set', '--architecture',
                  '2:' + pin + ' ' + ' '.join(modules), src / (modules[0] + '.form'), out)
    start = b'target=x86-64-system (not cycles)\n'
    require(results.count(start) == 1 and {p.name for p in out.iterdir()} ==
            {name + '.s' for name in modules}, 'missing checked boot code')
    log, report = results.split(start)
    log = log.splitlines()
    parts = [(out / (name + '.s')).read_bytes() for name in modules]
    report = start + report
    _work(contract, parts, report)
    work_file = work / 'boot.work'
    work_file.write_bytes(report)
    run(work, 'bash', kernel / 'check-effects.sh', work_file)
    annotation = f'\nsystem implements {contract}\n'.encode()
    for name in modules:
        path = src / (name + '.form')
        # As in the normal checked FIP link, only the quotation adapter
        # needs the profile annotation stripped. Never compile this copy.
        raw = path.read_bytes()
        require(raw.count(annotation) == 1, 'missing profile annotation')
        (q / path.name).write_bytes(raw.replace(annotation, b'\nsystem\n'))
    for line in profile.decode().splitlines():
        kind, name, *args = line.split()
        if kind in ('flow', 'law', 'cut'):
            claim = ('Law_' if kind == 'law' else 'Flow_') + name
            if kind == 'cut':
                claim += '_' + args[0]
            receipt = f'checked Arch{claim} by term'.encode()
            require(receipt in log, f'missing Form receipt: {claim}')
    asm = b''.join(parts) + tail
    (work / 'boot.s').write_bytes(asm)
    run(work, 'clang', '-target', 'x86_64-linux-gnu', '-c', 'boot.s', '-o', 'boot.o')
    run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-o', 'boot.elf', 'boot.o')
    elf = work / 'boot.elf'
    elf.chmod(0o600)  # Quotes only. Neither ELF belongs in a host execution path.
    image = elf.read_bytes()
    result = run(work, 'bash', q / 'machine/check.sh', root / 'form', 'linux', elf, ','.join(modules))
    require(f'Form: checked {rows} linked machine propositions'.encode() in result.splitlines(),
            'machine rows missing')
    require(elf.read_bytes() == image and work_file.read_bytes() == report and _inputs(root) == inputs,
            'compiler, work, evidence or ELF changed')
    return image, asm


def loader(root, work):
    """Lower actual Form modules once. Return checked RX bytes and their assembly."""
    # Section length cannot affect the RX region. Use a one-byte payload
    # for ELF quotation and require byte identity with the entire PE RX.
    (work / 'payload.bin').write_bytes(b'\0')
    deps = ('Words', 'Frame', 'Virtual', 'EfiPlan', 'EfiLayout')
    elf, asm = _link(root, work, root / 'scripts/kernel', 'EfiProfile', PROFILE,
                     MODULES, deps, 128, DATA)
    return _text(elf), asm


def observer(root, work):
    """Return the same guarded /init as inert data for both disposable guests."""
    pin = '099bfbc2164c9ecddf695366d59e8a12a3864c5ef15821f334af05b0c0267de9'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'BootContract', pin,
                   ('BootEntry', 'BootProbe'), ('XpsWords', 'SleepLayout', 'BootPlans'), 173)
    require(digest(elf) == '700989320e4e81fb82ea0cc75f08f947df591773168a33fa510cc7b4820bc5b4',
            'unreviewed observer ELF')
    return elf


def mount_observer(root, work):
    """The statx adapter, data strings and syscall plans are part of the same ELF."""
    pin = 'c0e5ac0d3c3162bf3da0b4f5bf9fa9855e6da497478ca659fa57824f037ff0c6'
    elf, _ = _link(root, work, Path(__file__).resolve().parent, 'MountContract', pin,
                   ('MountEntry', 'MountProbe'), ('XpsWords', 'SleepLayout', 'MountPlans'), 341)
    require(digest(elf) == 'd4132fb1d82f5fa1fb456d0a27589ae076d5a76a596af0eb35bf9de4be212f1a',
            'unreviewed mount probe ELF')
    return elf


def supervisor(pkg):
    """Materialize exactly the normal builder's low 1 MiB supervisor, including zero BSS."""
    path = pkg / 'form-kernel.elf'
    image = path.read_bytes()
    boundaries = tuple(map(int, run(pkg, pkg / 'seal', data=image).split()))
    run(pkg, 'bash', pkg.parents[1] / 'scripts/kernel/check-link.sh', path)
    require(path.read_bytes() == image and unpack_from('<I', image, 24)[0] == 0x10000c,
            'changed supervisor or wrong Multiboot entry')
    flat = bytearray(0x100000)
    end = 0x100000
    for slot, flags in enumerate((5, 4, 6), 1):
        kind, off, va, pa, size, mem, mode, align = unpack_from('<8I', image, 52 + 32 * slot)
        require(kind == 1 and va == pa == (end + 4095) & ~4095 and mode == flags and
                align == 4096 and 0 < size <= mem and off + size <= len(image) and
                pa + mem <= 0x200000, 'supervisor cannot fit the reserved window')
        start = pa - 0x100000
        flat[start:start+size] = image[off:off+size]
        end = pa + mem
        if slot == 2:
            ro = pa
        elif slot == 3:
            require((ro, pa, end) == boundaries, 'disagree with Form seal')
    require(unpack_from('<3I', flat) == (0x1badb002, 3, 0xe4524ffb), 'missing Multiboot header')
    return bytes(flat)


def check_pe(image, text, bundle):
    """Exactly RX, immutable bundle and one non-executable DIR64 relocation block."""
    require(len(image) >= 1024 and image[:2] == b'MZ' and unpack_from('<I', image, 60) == (120,) and
            unpack_from('<4sHHIIIHH', image, 120) == (b'PE\0\0', 0x8664, 3, 0, 0, 0, 240, 0x22),
            'not the x64 PE twin')
    address = 0x140000000
    require(len(text) == 2362 and digest(text[:296]) == ADAPTER, 'unexpected EFI code')
    n = len(bundle) + 8
    size = (n + 511) & ~511
    reloc = 0x2000 + ((n + 4095) & ~4095)
    require(unpack_from('<H', image, 144) == (0x20b,) and
            unpack_from('<IIIIIQII', image, 148) ==
            (0xa00, size + 512, 0, 4096, 4096, address, 4096, 512) and
            unpack_from('<IIIHH', image, 200) == (reloc + 4096, 1024, 0, 10, 0x8160) and
            unpack_from('<II', image, 248) == (0, 16), 'unexpected EFI load geometry')
    require(image[256:384] == bytes(40) + pack('<II', reloc, 12) + bytes(80),
            'unexpected import, fixup or directory')
    code = (b'.text', 2362, 4096, 0xa00, 1024, 0x60000020)
    data = (b'.rodata', n, 8192, size, 0xe00, 0x40000040)
    fixup = (b'.reloc', 12, reloc, 512, 0xe00 + size, 0x42000040)
    for i, (name, used, rva, stored, pos, flags) in enumerate((code, data, fixup)):
        require(image[384+i*40:424+i*40] == pack('<8s4I12xI', name, used, rva, stored, pos, flags),
                f'unexpected PE section {name}')
    require(image[504:1024] == bytes(520) and image[1024:0xe00] == text.ljust(0xa00, b'\xcc'),
            'different executable bytes')
    p = 0xe00 + size
    require(image[0xe00:0xe08] == pack('<Q', address + 0x2008) and
            image[0xe08:0xe00+n] == bundle and not any(image[0xe00+n:p]),
            'payload pointer or kernel bundle drift')
    require(image[p:] == pack('<IIHH', 0x2000, 12, 0xa000, 0) + bytes(500),
            'extra or misplaced relocations')


def application(d, checked_loader, flat, initrd):
    require(len(flat) == 0x100000 and 0 < len(initrd) <= 64 << 20, 'invalid EFI payload length')
    text, asm = checked_loader
    bundle = pack('<QQ', len(initrd), 0x100010 + len(initrd)) + flat + initrd
    (d / 'boot.s').write_bytes(asm)
    (d / 'payload.bin').write_bytes(bundle)
    run(d, 'clang', '-target', 'x86_64-pc-win32', '-c', 'boot.s', '-o', 'boot.obj')
    run(d, 'lld-link', '/nodefaultlib', '/machine:x64', '/subsystem:efi_application',
        '/entry:_start', '/timestamp:0', '/section:.rodata,R', '/out:boot.efi', 'boot.obj')
    image = (d / 'boot.efi').read_bytes()
    check_pe(image, text, bundle)
    return image
