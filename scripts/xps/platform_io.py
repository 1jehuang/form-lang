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
           'Dmar', 'Vtd', 'PadContacts', 'PadSynaptics', 'WlanCard', 'WlanContext',
           'WlanUcode', 'WlanRfh', 'WlanMld', 'WlanBoot', 'WlanPower', 'WlanDma',
           'WlanKick', 'WlanBind', 'WlanCommand', 'WlanPnvm', 'WlanNotify',
           'WlanIrq', 'WlanPhy', 'WlanDispatch', 'WlanNvm', 'WlanStop', 'WlanProbe',
           'WlanReset', 'WlanDrain', 'WlanClose', 'WlanClock', 'WlanPrph',
           'WlanCsr', 'WlanPort', 'WlanHeld', 'WlanAck', 'WlanFlush', 'WlanOff',
           'WlanWake', 'WlanSense', 'VtdPort', 'PadPort', 'PadLink',
           'WlanDomain', 'WlanUnit',
           'XgGrant', 'XgIdentify', 'XgControl', 'XgQueue',
           'XgDrive', 'XgDomain',
           'DualRoot', 'DualUnit', 'XgLeaseMap', 'XgLease', 'XgMediation')
PROFILE = '0973d80e56c0fc90204ed1f6fb9b29788869eb2b91bbefc7a95964d5c2d228a6'
APPROVAL = '559d3aa7af15933e2212a823e6efc5fda237a153a66565b84ba263330b277192'
WORK = '418f2ab8a21a3816b7f1a0408940a59aadfdd7f206142237ad6a0685e4937870'
ROWS = 9976  # Ordered work, including control labels.
LINKED = 9444  # Closed claims for the emitted procedure and statement rows.
RX = '03747447065fdbd235b64a15bd9898775aae65dfbf1210e05f61376b01e0e38c'


def _receipts(profile, log):
    facts = []
    for line in profile.decode('ascii').splitlines():
        kind, name, *args = line.split()
        if kind in ('law', 'flow', 'cut'):
            claim = ('Law_' if kind == 'law' else 'Flow_') + name
            if kind == 'cut':
                claim += '_' + args[0]
            facts.append(f'checked Arch{claim} by term'.encode())
    require(len(facts) == len(set(facts)) == 909 and all(log.count(row) == 1 for row in facts),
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
