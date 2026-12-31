"""Link only the diskless console device. Never open or edit a supervisor file."""
from pathlib import Path
import shutil
from struct import unpack_from

if __package__:
    from . import efi_kernel as efi
else:
    import efi_kernel as efi


# Last slice is the unmodified bootStop continuation, not part of the device.
_SITES = ('Put', 'Burst', 'Debug', 'Halt', 'Stop')
_CUTS = (0x5b0, 0x5c1, 0x5c6, 0x5de, 0x601, 0x604)
_CONSOLE = bytes.fromhex(
    'b0039090b001909031c0909089f89090c3'
    '89f89090c3'
    '89f8909089d189d09090c1e8089090bae9000000fc9090c3'
    'fab0049090b001909031c0909089f89090400fb6c7ba7e00000039d00f47c2ffc09090')
# The reviewed ISA/ABI and proof root, separated by NUL. Never generate
# claims from a proposed encoding. Only the input tapes vary per link.
_PROOF = 'dbd73f4ae62003f43380b899f7e466e8062e5a751b35d8b5a89b436ce1844590'


def _tape(data):
    if len(data) > 10:
        return f'(xJoin {_tape(data[:10])} {_tape(data[10:])})'
    return f'(x{len(data)} ' + ' '.join(f'b{b:02x}' for b in data) + ')'


def _quote(src, dst):
    lines = ['import ConsoleIo']

    def literal(name, data):
        lines.append(f'def q{name} : XTape := {_tape(data)}')

    def pc(name, offset):
        literal(name, (efi.LOW_BASE + offset).to_bytes(8, 'little'))

    pc('Base', 0)
    pc('Limit', len(src))
    pc('End', _CUTS[-1])
    for name, start, end in zip(_SITES, _CUTS[:-1], _CUTS[1:], strict=True):
        pc(name, start)
        literal(name + 'Src', src[start:end])
        literal(name + 'Dst', dst[start:end])
    return ('\n'.join(lines) + '\n').encode('ascii')


def _link(flat):
    return flat[:0x5b0] + _CONSOLE + flat[0x601:]


def bind(root, work, flat):
    """Check a new image from this snapshot's fresh efi_kernel.supervisor bytes."""
    efi.require(type(flat) is bytes and len(flat) == efi.LOW_BYTES, 'wrong console input')
    efi.require(not work.is_symlink() and work.is_dir() and not any(work.iterdir()),
                'console proof needs an empty private directory')
    bound = _link(flat)
    # Instantiate ciCheckedFrame with the common prefix and suffix. This
    # compares every outside byte directly, including the entire zero BSS.
    efi.require(type(bound) is bytes and len(bound) == len(flat) and
                flat[:0x5b0] == bound[:0x5b0] and flat[0x601:] == bound[0x601:],
                'console binding changed the surrounding image')

    inputs = efi._inputs(root)  # Normal compiler and machine evidence pins.
    sources = {name: Path(__file__).with_name(name + '.form').read_bytes()
               for name in ('ConsoleIo', 'ConsoleIoCheck')}
    efi.require(efi.digest(b'\0'.join(sources.values())) == _PROOF, 'unreviewed console proof')
    for name in ('Octets', 'BootImage', 'EntryImage', 'GatePC'):
        sources[name] = (root / 'scripts/kernel/machine' / (name + '.form')).read_bytes()
    sources['ConsoleIoBytes'] = _quote(flat, bound)
    for name, data in sources.items():
        with (work / (name + '.form')).open('xb') as stream:
            stream.write(data)

    log = efi.run(work, root.resolve() / 'form', '--check', 'ConsoleIoCheck.form').splitlines()
    for name in ('Base', 'Limit', 'End', *_SITES, 'Loop', 'Extent', 'Frame'):
        efi.require(log.count(f'checked ciChecked{name} by term'.encode()) == 1,
                    f'missing console proof: {name}')
    efi.require(efi._inputs(root) == inputs and
                all((work / (name + '.form')).read_bytes() == data for name, data in sources.items()),
                'console evidence changed during check')
    return bound


# smCount and smDoor are the final two translated procedures in the
# standard EFI twin. Their source and destination links are checked
# separately. This binding is never used by the portable guest, the
# kernel publisher, the external disk transport or the panel fixture.
_TWIN = '13d2bfff31b5910958b400e8f7c6d5026665a10d088b4781c0b995487002c6e1'
_PROVIDER = 'e59bfa3ef1ba49b8d42b8f2ab8e1fea14b35e4305abcf6e38f33d8e03d6c198f'
_QUIET = '74125d4af0f1ff39f9d4f574c69719033982b7b26986d937f453f9e0adf903bc'
_NATIVE = '225109842c177eb90c519ec188e3ee13aa14f1fc642bba228c8eae7ec7b5c55c'
_SLOTS = (('Count', 'cpuCount', 'kMemory', 0xacc, 98, 96),
          ('Door', 'twinDoor', 'fdTransfer', 0x712a9, 284, 249))
_TEXT = 0x7efda


def _symbols(path, expected):
    before = path.read_bytes()
    table = {}
    for line in efi.run(path.parent, 'nm', '-n', '--', path).splitlines():
        addr, kind, name = line.decode('ascii').split()
        if name in expected:
            efi.require(name not in table, 'duplicate native symbol')
            table[name] = (kind, int(addr, 16))
    efi.require(table == expected and path.read_bytes() == before, 'unexpected native symbols')
    return {name: val for name, (_, val) in table.items()}, before


def _providers(kernel, loader, flat, text):
    # The supervisor and loader were already admitted independently.
    # Check the origins and next procedure boundaries on those same ELFs.
    symbols = {'arena': ('B', 0x1cc000), 'twinPage': ('B', 0x2f9000)}
    for _, name, stop, pos, size, _ in _SLOTS:
        symbols[name] = ('T', efi.LOW_BASE + pos)
        symbols[stop] = ('T', efi.LOW_BASE + pos + size)
    symbols.update(fk_0_cpuCount=symbols['cpuCount'], fk_2_twinDoor=symbols['twinDoor'])
    pcs, old = _symbols(kernel, symbols)
    origin = 0x401000 + efi.RX_SIZE - 345
    entries, candidate = _symbols(loader, {'smCount': ('T', origin), 'fk_0_smCount': ('T', origin),
                                           'smDoor': ('T', origin + 96), 'fk_2_smDoor': ('T', origin + 96)})
    efi.require(efi._text(candidate) == text and len(text) == efi.RX_SIZE and
                type(flat) is bytes and len(flat) == efi.LOW_BYTES and efi.digest(flat) == _QUIET and
                old[4096+0x601:4096+_TEXT] == flat[0x601:_TEXT] and
                not any(flat[pcs['twinPage']-efi.LOW_BASE:0x217000]), 'unreviewed native preimage')
    bodies = {}
    for key, _, _, _, _, n in _SLOTS:
        offset = entries['sm' + key] - 0x401000
        bodies[key] = text[offset:offset+n]
        efi.require(len(bodies[key]) == n and bodies[key].endswith(b'\xc9\xc3'), 'short native procedure')
    efi.require(bodies['Count'] + bodies['Door'] == text[-345:], 'wrong native extent')
    return pcs, bodies


def _install(flat, bodies):
    dst = bytearray(flat)
    for key, _, _, pos, size, _ in _SLOTS:
        dst[pos:pos+size] = bodies[key].ljust(size, b'\x90')
    return bytes(dst)


def _native_quote(pcs, bodies, flat, dst):
    lines = ['import ConsoleTwin']

    def literal(name, data):
        lines.append(f'def q{name} : XTape := {_tape(data)}')

    def address(tag, name):
        literal(tag, pcs[name].to_bytes(8, 'little'))

    address('Arena', 'arena')
    address('Bank', 'twinPage')
    for key, name, stop, pos, size, _ in _SLOTS:
        address(key + 'PC', name)
        address(key + 'End', stop)
        literal(key + 'Body', bodies[key])
        literal(key + 'Src', flat[pos:pos+size])
        literal(key + 'Dst', dst[pos:pos+size])
    return ('\n'.join(lines) + '\n').encode('ascii')


# The supervisor is a Multiboot ELF32 container with 64-bit bodies.
# Present a non-executable ELF64 quotation of its *exact* resulting RX at
# the same PCs to the standard checker. The only translated rows in this
# second pass are the two replacements. Three opaque intervals are checked
# against the already admitted supervisor by the frame comparison below.
_WRAPPER = b'''.text
.globl _start
_start:
.incbin "supervisor.rx"
.set smCount, _start+0xacc
.set fk_0_smCount, smCount
.set cnGap, smCount+96
.set smDoor, _start+0x712a9
.set fk_2_smDoor, smDoor
.set cnTail, smDoor+249
.section .rodata
.byte 0
'''


def _recheck(root, work, dst):
    kernel = root / 'scripts/kernel'
    source = (kernel / 'EfiTwin.form').read_bytes()
    efi.require(efi.digest(source) == _PROVIDER, 'unreviewed native lowering')
    annotation = b'system implements EfiProfile\n'
    arm = b'proc smDoor op page\n'
    efi.require(source.count(annotation) == source.count(arm) == 1, 'unexpected native bodies')
    source = source.replace(annotation, b'system\nmachine _start:\n')
    source = source.replace(arm, b'machine cnGap:\n' + arm) + b'machine cnTail:\n'
    inputs = {'ConsoleSites.form': source, 'supervisor.rx': dst[:_TEXT], 'sites.s': _WRAPPER}
    for name in ('EfiTwinPlan.form', 'Words.form'):
        inputs[name] = (kernel / name).read_bytes()
    for name, data in inputs.items():
        with (work / name).open('xb') as stream:
            stream.write(data)
    shutil.copytree(kernel / 'machine', work / 'machine')
    efi.run(work, 'as', '--64', '-o', 'sites.o', 'sites.s')
    efi.run(work, 'ld', '--fatal-warnings', '-z', 'noexecstack', '-Ttext=0x100000',
            '-o', 'sites.elf', 'sites.o')
    elf = work / 'sites.elf'
    elf.chmod(0o600)
    image = elf.read_bytes()
    efi.require(unpack_from('<II6Q', image, 120) ==
                (1, 5, 4096, efi.LOW_BASE, efi.LOW_BASE, _TEXT, _TEXT, 4096) and
                image[4096:4096+_TEXT] == dst[:_TEXT], 'wrong native quotation')
    result = efi.run(work, 'bash', 'machine/check.sh', root / 'form', 'linux', elf, 'ConsoleSites')
    efi.require(result.splitlines() == [b'Form: checked 26 linked machine propositions'] and elf.read_bytes() == image and
        all((work / name).read_bytes() == data for name, data in inputs.items()),
        'native site evidence mismatch')


def native(root, work, link, original, text):
    """The sole binding used after the standard supervisor and loader checks."""
    inputs = efi._inputs(root)
    flat = bind(root, work, original)
    pcs, bodies = _providers(root / '.lake/serverless/form-kernel.elf', link / 'boot.elf', flat, text)
    dst = _install(flat, bodies)
    efi.require(type(dst) is bytes and len(dst) == len(flat) and dst[:0xacc] == flat[:0xacc] and
                dst[0xb2e:0x712a9] == flat[0xb2e:0x712a9] and dst[0x713c5:] == flat[0x713c5:],
                'native binding changed surrounding image')
    sources = {name: Path(__file__).with_name(name + '.form').read_bytes()
               for name in ('ConsoleTwin', 'ConsoleTwinCheck')}
    efi.require(efi.digest(b'\0'.join(sources.values())) == _TWIN, 'unreviewed native proof')
    sources['ConsoleTwinBytes'] = _native_quote(pcs, bodies, flat, dst)
    for name, data in sources.items():
        with (work / (name + '.form')).open('xb') as stream:
            stream.write(data)
    log = efi.run(work, root / 'form', '--check', 'ConsoleTwinCheck.form').splitlines()
    for name in ('CountPC', 'CountEnd', 'DoorPC', 'DoorEnd', 'Arena', 'Bank',
                 'CountExtent', 'DoorExtent', 'Count', 'Door', 'Frame'):
        efi.require(log.count(f'checked cnChecked{name} by term'.encode()) == 1,
                    'missing native proof: ' + name)
    _recheck(root, work, dst)
    efi.require(efi._inputs(root) == inputs and efi.digest(dst) == _NATIVE and
                all((work / (name + '.form')).read_bytes() == data for name, data in sources.items()),
                'native supervisor or evidence changed')
    return dst
