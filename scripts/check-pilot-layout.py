#!/usr/bin/env python3
"""Static inventory of check-mailbox-boot.sh's linked kernel and objcopy output.

Checks the specific kernel.ld layout, not runtime page permissions, instruction
semantics, loader behavior or provenance. Neither input is executed.
"""
from pathlib import Path
import argparse
import struct


BASE, USER, PAGE = 0x100000, 0x200000, 4096
MAGIC = 0x1BADB002
MULTIBOOT = struct.pack('<III', MAGIC, 0, (-MAGIC) & 0xffffffff)
# Section name, type, flags for each PT_LOAD in link order.
LAYOUT = (
    (('.multiboot', 1, 2), ('.text', 1, 6), ('.rodata', 1, 2)),
    (('.data', 1, 3), ('.bss', 8, 3)),
    (('.controller', 1, 6),),
    (('.user', 1, 6),),
)
PAGES = {stem + job: (4 if stem == 'job' else 1) * PAGE
         for job in 'AB' for stem in ('root', 'l3', 'l2', 'l1', 'data', 'stack', 'job')}
PAGES['idt'] = PAGE
REQUIRED = {
    '.controller': 'pilot_wipe wipe_failed wipe_exit offer release service boot_cases serial_cases'.split(),
    '.rodata': ['vectors'],
    '.text': ('gate timer_gate yield_gate exit_gate interrupt trace _start resume enter_guest form_dispatch form_reset '
              'start_service end_service pilot_success pilot_putc pilot_exit failed').split(),
    '.user': 'user_entry fault_probe timer_probe form_invoke'.split(),
    '.data': [*PAGES, 'idtr', 'current', 'next', 'tss'],
    '.bss': ('expected_vector', 'pilot_sp', 'pilot_calls', 'pilot_top', 'packet'),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def inventory(data, bits):
    wide = bits == 64

    def block(off, size):
        require(off + size <= len(data), 'truncated ELF')
        return data[off:off + size]

    def records(fmt, off, count, stride):
        require(stride == struct.calcsize(fmt), 'bad ELF record size')
        return struct.iter_unpack(fmt, block(off, count * stride))

    header = '<16sHHIQQQI6H' if wide else '<16sHH5I6H'
    ident, kind, arch, ver, entry, ph, sh, flags, eh, ps, pn, ss, sn, names = struct.unpack_from(header, data)
    require(ident[:7] == (b'\x7fELF\x02\x01\x01' if wide else b'\x7fELF\x01\x01\x01')
            and (kind, arch, ver, flags) == (2, 62 if wide else 3, 1, 0)
            and eh == struct.calcsize(header), f'bad ELF{bits} executable header')

    # Compare initializers AND zero-fill lengths, not just flattened bytes.
    loads = []
    for row in records('<II6Q' if wide else '<8I', ph, pn, ps):
        if wide:
            typ, perm, off, va, pa, filesz, memsz, align = row
        else:
            typ, off, va, pa, filesz, memsz, perm, align = row
        if typ == 0x6474e551:  # PT_GNU_STACK
            require(perm == 6 and filesz == memsz == 0, 'unexpected GNU stack')
            continue
        require(typ == 1, 'dynamic, interpreter or unexpected program header')
        require(va == pa and align == PAGE and va % PAGE == off % PAGE == 0
                and 0 < filesz <= memsz and va + memsz <= USER + PAGE, 'bad PT_LOAD bounds')
        require(not loads or loads[-1][0] + loads[-1][2] <= va, 'overlapping PT_LOAD')
        loads.append((va, off, memsz, perm, block(off, filesz)))
    require([load[3] for load in loads] == [5, 6, 5, 5] and loads[0][0] == BASE
            and loads[0][1] == PAGE and loads[3][0] == USER,
            'expected supervisor RX/RW/RX then user RX')

    sections = list(records('<II4QIIQQ' if wide else '<10I', sh, sn, ss))

    def strings(index):
        require(index < sn and sections[index][1] == 3, 'bad string table')
        table = block(*sections[index][4:6])

        def get(start):
            end = table.find(b'\0', start)
            require(end >= start, 'bad string offset')
            return table[start:end].decode('ascii')
        return get

    label = strings(names)
    by_name = {label(section[0]): i for i, section in enumerate(sections)}
    expected = {name for group in LAYOUT for name, _, _ in group}
    require(len(by_name) == sn and {name for name, i in by_name.items() if sections[i][2] & 2} == expected,
            'duplicate or unexpected allocated sections')
    require(all(s[1] in (0, 1, 2, 3, 8) for s in sections), 'dynamic, relocation or unexpected section')
    placement = {}
    for (va, off, memsz, _, payload), group in zip(loads, LAYOUT):
        end = va
        for name, typ, flags in group:
            _, actual, attrs, addr, pos, size, *_ = sections[by_name[name]]
            require((actual, attrs) == (typ, flags) and end <= addr and size > 0
                    and pos == off + addr - va, f'bad {name} placement')
            end = addr + size
            if typ == 8:
                require(addr == va + len(payload), 'bad BSS zero-fill start')
            else:
                require(end <= va + len(payload), f'unbacked {name}')
            placement[name] = (addr, end)
        require(end == va + memsz, 'bad PT_LOAD extent')
    first = loads[0][1]
    require(placement['.multiboot'] == (BASE, BASE + len(MULTIBOOT))
            and first + len(MULTIBOOT) <= 8192 and loads[0][4].startswith(MULTIBOOT)
            and all(data[i:i + 4] != MULTIBOOT[:4] for i in range(0, first, 4)),
            'bad or shadowed Multiboot v1 header')

    symtabs = [s for s in sections if s[1] == 2]
    require(len(symtabs) == 1, 'expected one static symbol table')
    _, _, _, _, off, size, link, _, _, stride = symtabs[0]
    require(stride and size % stride == 0, 'bad symbol table size')
    label = strings(link)
    wanted = {name: sec for sec, names in REQUIRED.items() for name in names}
    symbols = {}
    devices = []
    for i, row in enumerate(records('<IBBHQQ' if wide else '<IIIBBH', off, size // stride, stride)):
        if not i:
            require(not any(row), 'invalid null symbol')
            continue
        if wide:
            key, info, other, index, addr, length = row
        else:
            key, addr, length, info, other, index = row
        name = label(key)
        require(0 < index < sn or index == 0xfff1, f'undefined or invalid symbol {name}')
        if name == 'd' and index == by_name['.bss']:
            devices.append((addr, length))
        if name in wanted:
            sec = wanted[name]
            start, end = placement[sec]
            require(name not in symbols and index == by_name[sec] and start <= addr
                    and addr + max(length, PAGES.get(name, 1)) <= end, f'bad symbol {name}')
            symbols[name] = (addr, length, info, other)
    require(symbols.keys() == wanted.keys(), f'missing symbols: {sorted(wanted.keys() - symbols.keys())}')
    address = {name: fields[0] for name, fields in symbols.items()}
    require(entry == address['_start'] == placement['.text'][0] and address['user_entry'] == USER,
            'bad entry point')
    # ServicePilotFrame / BootPair placement and PairedImage.resumeSetup.
    require(loads[3][1] == 0x19000, 'unexpected user code file mapping')
    for name, value in {'form_dispatch': 0x100670, 'form_reset': 0x1006c0, 'form_invoke': 0x200030,
                        'vectors': 0x100740, 'gate': 0x100125, 'idtr': 0x1010ae, 'idt': 0x102000,
                        'timer_gate': 0x100223, 'yield_gate': 0x100229, 'exit_gate': 0x100232,
                        'pilot_wipe': 0x11d000, 'wipe_failed': 0x11d054, 'wipe_exit': 0x11d059,
                        'fault_probe': 0x200009, 'timer_probe': 0x200019,
                        'start_service': 0x100383, 'enter_guest': 0x10040f, 'pilot_success': 0x1005f9,
                        'pilot_exit': 0x100664, 'trace': 0x100506, 'end_service': 0x10051d, 'failed': 0x100629,
                        'expected_vector': 0x117000, 'pilot_sp': 0x117010, 'pilot_top': 0x11b020,
                        'interrupt': 0x100239, 'resume': 0x100337, 'current': 0x101128, 'next': 0x101130,
                        'tss': 0x1010c0, 'dataA': 0x107000, 'jobA': 0x109000,
                        'dataB': 0x111000, 'jobB': 0x113000}.items():
        require(address[name] == value, f'paired placement mismatch for {name}')
    # The C compiler may move these functions. Resolve each actual CALL
    # against its symbol rather than assuming the same compiler and offsets.
    for pc, target in ((0x1003d5, 'boot_cases'), (0x1003f2, 'serial_cases')):
        offset = pc - loads[0][0]
        opcode, rel = struct.unpack_from('<Bi', loads[0][4], offset)
        require(opcode == 0xe8 and pc + 5 + rel == address[target], f'bad call to {target}')
    for sec in ('.text', '.controller', '.user'):
        end = placement[sec][0]
        for name in sorted(REQUIRED[sec], key=address.get):
            require(address[name] >= end, f'overlapping code symbol {name}')
            end = address[name] + max(1, symbols[name][1])
    end = placement['.data'][0]
    for name in sorted(PAGES, key=address.get):
        require(address[name] % PAGE == 0 and address[name] >= end, f'overlapping or unaligned {name}')
        end = address[name] + PAGES[name]
    for job in 'AB':
        require(address['stack' + job] == address['data' + job] + PAGE, 'noncontiguous private arena')
    require(loads[1][:2] == (0x101000, 0x2000) and len(loads[1][4]) == 0x16000,
            'unexpected KBootPages file-to-RAM mapping')
    require(placement['.bss'] == (0x117000, 0x11c600) and loads[2][1] == 0x18000
            and placement['.controller'][1] <= USER,
            'pilot outside protected range')
    # fixture.inc's 16 KiB stack ends just before the C objects. Both C
    # translation units have a local device named d, not one shared device.
    require(address['expected_vector'] + 8 <= address['pilot_sp']
            and address['pilot_sp'] + 8 == address['pilot_calls']
            and address['pilot_calls'] + 8 + 16384 == address['pilot_top']
            and address['pilot_top'] % 16 == 0, 'bad pilot stack layout')
    require(len(devices) == 2 and all(size == 608 + 256 * 8 and addr % 8 == 0
            for addr, size in devices) and symbols['packet'][1] == 268, 'bad device or packet storage')
    end = address['pilot_top']
    for addr, size in sorted(devices + [symbols['packet'][:2]]):
        require(end <= addr and size and addr + size <= placement['.bss'][1], 'bad C storage layout')
        end = addr + size
    image = [(va, payload, memsz - len(payload)) for va, _, memsz, _, payload in loads]
    return image, placement, symbols, sorted(devices)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kernel', type=Path)
    parser.add_argument('pilot', type=Path)
    args = parser.parse_args()
    try:
        kernel = inventory(args.kernel.read_bytes(), 64)
        pilot = inventory(args.pilot.read_bytes(), 32)
        require(kernel[0] == pilot[0], 'PT_LOAD bytes or zero-fill differ')
        require(kernel[1:] == pilot[1:], 'section or required symbol placement differs')
    except (OSError, ValueError, struct.error) as exc:
        parser.error(str(exc))
    print('pilot layout: Multiboot v1, static ELF64/ELF32 PT_LOAD match:',
          ', '.join(f'{va:#x}: {len(payload)} file + {zeros} zero' for va, payload, zeros in pilot[0]))


if __name__ == '__main__':
    main()
