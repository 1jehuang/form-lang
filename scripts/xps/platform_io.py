"""Build the Form x86-64 device protocol library; never load its code on the host."""
from pathlib import Path
import re
import shutil
from struct import unpack_from

if __package__:
    from .efi_kernel import _inputs, digest, require
    from .guest_build import run
else:
    from efi_kernel import _inputs, digest, require
    from guest_build import run

HERE = Path(__file__).resolve().parent
MODULES = ('CoreMap', 'NvmIo', 'IntelBlt', 'PadHid', 'HdaPcm', 'WlanData',
           'NvmIdentify', 'HdaRoute', 'CorePark', 'PadBus', 'PadReport',
           'HdaStream', 'HdaRings', 'WlanBuffer', 'NvmAdmin', 'NvmDoor',
           'PadRequest', 'PadMotion', 'CoreWake', 'IntelCopy', 'IntelQueue',
           'WlanRx', 'PadSession', 'IntelBand', 'CoreSuspend', 'WlanDeliver',
           'Dmar', 'Vtd', 'PadContacts', 'PadConfirm', 'PadSynaptics', 'WlanCard', 'WlanContext',
           'WlanUcode', 'WlanRfh', 'WlanMld', 'WlanBoot', 'WlanPower', 'WlanDma',
           'WlanKick', 'WlanBind', 'WlanCommand', 'WlanPnvm', 'WlanNotify',
           'WlanIrq', 'WlanPhy', 'WlanDispatch', 'WlanNvm', 'WlanStop', 'WlanProbe',
           'WlanReset', 'WlanDrain', 'WlanClose', 'WlanClock', 'WlanPrph',
           'WlanCsr', 'WlanPort', 'WlanHeld', 'WlanAck', 'WlanFlush', 'WlanOff',
           'WlanWake', 'WlanSense', 'VtdPort', 'PadPort', 'PadLink',
           'WlanDomain', 'WlanUnit',
           'XgGrant', 'XgIdentify', 'XgControl', 'XgQueue',
           'XgDrive', 'XgDomain',
           'DualRoot', 'DualUnit', 'XgLeaseMap', 'XgLease', 'XgMediation',
           'WlanAntenna', 'WlanRuntime', 'CoreIdle', 'SdwId', 'XgRetire')
PROFILE = '9cbbcf32dee483b729af003d9713bcdb65063927bdb162e197bcea23adf499e4'
APPROVAL = '45ddbaa17bfdf6d10c48dbcde473a6e31f0212e467980d772a55aba0b4107f58'
WORK = '848d6362ddba7f224cc9932c5fac288c83960d209cf6c92dc6558ff16fa77493'
ROWS = 11065  # Ordered work, including control labels.
LINKED = 10533  # Closed claims for the emitted procedure and statement rows.
RX = '4f09e4fa38f78004fc1a2a021d6b8b003713329cd518f2881d6ed2e218fc41f3'


def _receipts(profile, log):
    facts = []
    for line in profile.decode('ascii').splitlines():
        kind, name, *args = line.split()
        if kind in ('law', 'flow', 'cut'):
            claim = ('Law_' if kind == 'law' else 'Flow_') + name
            if kind == 'cut':
                claim += '_' + args[0]
            facts.append(f'checked Arch{claim} by term'.encode())
    require(len(facts) == len(set(facts)) == 1035 and all(log.count(row) == 1 for row in facts),
            'missing hardware protocol receipt')


def _unit(root, src, out):
    profile = (src / 'XpsIo.form').read_bytes()
    require(digest(profile) == PROFILE and profile.endswith(b'contract ' + APPROVAL.encode() + b'\n'),
            'unreviewed device profile')
    out.mkdir()
    key = '2:' + PROFILE + ':' + APPROVAL + ' ' + ' '.join(MODULES)
    result = run(out, root / 'form', '--assembly-set', '--architecture', key,
                 src / (MODULES[0] + '.form'), out)
    start = b'target=x86-64-system (not cycles)\n'
    require(result.count(start) == 1 and {p.name for p in out.iterdir()} ==
            {name + '.s' for name in MODULES}, 'incomplete device assembly set')
    log, data = result.split(start)
    _receipts(profile, log.splitlines())
    parts = [(out / (name + '.s')).read_bytes() for name in MODULES]
    report = start + data
    require(all(parts) and not any(b'\0' in x for x in (*parts, report)) and
            digest(b'\0'.join((*parts, report))) == WORK and
            report.count(b'\nrow ') == ROWS and b'\nmachine ' not in report,
            'unexpected device work or assembly')
    # The compiler uses unit-local labels; no byte or control-flow splicing.
    asm = b''.join(re.sub(rb'(?m)(^| )\.L(?=[0-9]+_)',
                          lambda m: m[1] + b'.L' + name.encode() + b'_', part)
                   for name, part in zip(MODULES, parts))
    return asm, report


def build(root, work):
    """Return the checked relocatable library and its resolved position-independent text.

    The caller must require the same contiguous RX bytes in its final product.
    The SC, LPSS and VT-d ports access caller-supplied register windows.
    No PCI mapping, port I/O, interrupt entry or firmware is supplied here.
    """
    inputs = _inputs(root)
    kernel = root / 'scripts/kernel'
    run(root, 'bash', kernel / 'check-model.sh', '--preflight')
    q = work / 'quote'
    q.mkdir()
    shutil.copytree(kernel / 'machine', q / 'machine')
    for name in ('XpsWords', 'XpsIo', *MODULES, *(n + 'Plan' for n in MODULES)):
        path = HERE / (name + '.form')
        require(path.is_file() and not path.is_symlink(), 'bad device input')
        shutil.copyfile(path, q / path.name)
    asm, report = _unit(root, q, work / 'units')
    # Only the quotation grammar takes the stripped header. Compile nothing
    # from this view, just as in the EFI loader.
    annotation = b'\nsystem implements XpsIo\n'
    for name in MODULES:
        path = q / (name + '.form')
        data = path.read_bytes()
        require(data.count(annotation) == 1, 'missing device profile annotation')
        path.write_bytes(data.replace(annotation, b'\nsystem\n'))
    record = work / 'drivers.work'
    record.write_bytes(report)
    run(work, 'bash', kernel / 'check-effects.sh', record)
    (work / 'drivers.s').write_bytes(asm)
    obj = work / 'drivers.o'
    run(work, 'clang', '-target', 'x86_64-linux-gnu', '-c', 'drivers.s', '-o', obj)
    library = obj.read_bytes()
    # Quotation needs an ELF executable map. _start is an alias only, the
    # read-only segment is a single byte and the twin is never executed.
    run(work, 'as', '-o', 'anchor.o', '-', data=b'.section .rodata\n.byte 0\n')
    twin = work / 'drivers.elf'
    run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '--defsym=_start=fk_4_cmUnique',
        '-o', twin, obj, 'anchor.o')
    twin.chmod(0o600)
    before = twin.read_bytes()
    proof = run(work, 'bash', q / 'machine/check.sh', root / 'form', 'linux', twin, ','.join(MODULES))
    require(f'Form: checked {LINKED} linked machine propositions'.encode() in proof.splitlines(),
            'missing linked device proof')
    require(twin.read_bytes() == before and obj.read_bytes() == library and
            record.read_bytes() == report and _inputs(root) == inputs, 'device inputs changed')
    # elfMap has already checked the program headers. Extract only the RX load.
    ph = unpack_from('<II6Q', before, 120)
    require(ph[:3] == (1, 5, 4096) and ph[5] == ph[6] != 0, 'bad device text')
    text = before[4096:4096 + ph[5]]
    require(digest(text) == RX, 'unexpected linked device bytes')
    return library, text


VECTORS = dict.fromkeys((*MODULES, 'touch'), 0)


def observer(root, work):
    """Freestanding test fixture, called only by the two unprivileged VM runners."""
    return _guest(root, work, 'platform_vectors.c')


def replay(root, work):
    """The same checked bytes, with the XPS snapshot consumer as the caller."""
    return _guest(root, work, 'device_replay.c')


def _guest(root, work, source):
    library, text = build(root, work)
    obj = work / 'drivers.o'
    require(library == obj.read_bytes(), 'device object changed')
    run(work, 'clang', '-target', 'x86_64-linux-gnu', '-O2', '-Wall', '-Wextra', '-Werror',
        '-fno-pie', '-nostdlib', '-ffreestanding', '-fno-stack-protector', '-fno-builtin',
        '-mno-sse', '-mno-mmx', '-mno-red-zone', '-c', HERE / source, '-o', 'vectors.o')
    exe = work / 'vectors.elf'
    run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-o', exe, obj, 'vectors.o')
    exe.chmod(0o600)
    image = exe.read_bytes()
    require(unpack_from('<IIQ', image, 120) == (1, 5, 4096) and
            unpack_from('<Q', image, 152)[0] >= len(text) and
            image[4096:4096 + len(text)] == text and image.count(text) == 1,
            'device library changed during vector link')
    return image
