"""Link only the diskless console device. Never open or edit a supervisor file."""
from pathlib import Path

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
