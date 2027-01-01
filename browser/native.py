"""Independent ordinary Form source -> loaded x86-64 translation check.

Only a build-time rejection gate. The Python ELF reader and instruction
recipes are not a machine semantics proof. Never execute an image to check it.
"""
from collections import namedtuple
from hashlib import sha256
from pathlib import Path
import re
import struct
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
try:
    from browser import proof_sources
    from scripts.kernel import linked
finally:
    sys.path.pop(0)

require = linked.require
Segment = namedtuple('Segment', 'kind flags offset addr physical filesz memsz align')
Section = namedtuple('Section', 'name kind flags addr offset size link info align stride')
Symbol = namedtuple('Symbol', 'name info other section addr size')


def span(data, pos, size):
    require(0 <= pos <= len(data) and 0 <= size <= len(data) - pos, 'invalid file extent')
    return data[pos:pos + size]


def name_at(strings, at):
    require(0 <= at < len(strings), 'invalid string offset')
    end = strings.find(b'\0', at)
    require(end >= at, 'missing string terminator')
    return strings[at:end].decode('ascii')


class Image:
    """Bounded ELF64 reader for the PIE built by the browser linker."""
    def __init__(self, data):
        self.data = data
        ident, kind, machine, version, self.entry, ph, sh, _, size, ps, pn, ss, sn, names = (
            struct.unpack('<16sHHIQQQI6H', span(data, 0, 64)))
        require(ident[:7] == b'\x7fELF\x02\x01\x01' and (kind, machine, version) == (3, 62, 1),
                'expected x86-64 PIE')
        require((size, ps, ss) == (64, 56, 64) and 0 < pn <= 128 and 0 < names < sn <= 256,
                'unexpected header inventory')
        headers = [Segment(*s) for s in struct.iter_unpack('<II6Q', span(data, ph, ps * pn))]
        self.loads = [s for s in headers if s.kind == 1]
        end = 0
        for s in self.loads:
            require(s.flags in (4, 5, 6) and s.align == 4096 and s.filesz <= s.memsz
                    and s.addr % 4096 == s.offset % 4096 and s.addr >= end
                    and s.addr + s.memsz < 1 << 47, 'overlapping or invalid load segment')
            span(data, s.offset, s.filesz)
            end = linked.align(s.addr + s.memsz, 4096)
        require([s.flags for s in headers if s.kind == 0x6474e551] == [6], 'executable stack')
        self.sections = [Section(*s) for s in struct.iter_unpack('<II4QII2Q', span(data, sh, ss * sn))]
        strings = self.raw(self.sections[names])
        self.by_name = {}
        for i, section in enumerate(self.sections):
            name = name_at(strings, section.name)
            require(name not in self.by_name, f'duplicate section {name}')
            self.by_name[name] = i
        self.symbols = self.symbols_in('.symtab')
        self.globals = {}
        for name, sym in self.symbols:
            if sym.info >> 4 == 1 and sym.section:
                require(name not in self.globals, f'duplicate global {name}')
                self.globals[name] = sym
        self.code = self.loaded('.text', 5, 6)
        self.ro = self.loaded('.rodata', 4, 2)
        self.bss = self.loaded('.bss', 6, 3, zero=True)
        self.expect('_start', self.entry, '.text')
        dynamic, = [s for s in headers if s.kind == 2]
        self.dynamic = dynamic

    def __getitem__(self, name):
        return self.sections[self.by_name[name]]

    def raw(self, section):
        require(section.kind != 8, 'unexpected zero-fill section')
        return span(self.data, section.offset, section.size)

    def mapping(self, addr, length, flags):
        matches = [s for s in self.loads if s.addr <= addr and addr + length <= s.addr + s.memsz]
        require(len(matches) == 1 and matches[0].flags == flags, f'invalid mapping at {addr:#x}')
        return matches[0]

    def loaded(self, name, flags, attributes, zero=False):
        section = self[name]
        require((section.flags, section.kind) == (attributes, 8 if zero else 1), name)
        segment = self.mapping(section.addr, section.size, flags)
        if zero:
            require(section.addr >= segment.addr + segment.filesz, 'file-backed BSS')
        else:
            require(section.offset == segment.offset + section.addr - segment.addr and
                    section.offset + section.size <= segment.offset + segment.filesz,
                    f'{name}: section does not match loaded bytes')
        return section

    def symbols_in(self, name):
        section = self[name]
        require(section.kind == (2 if name == '.symtab' else 11) and section.stride == 24,
                'invalid symbol table')
        strings = self.raw(self.sections[section.link])
        return [(name_at(strings, s[0]), Symbol(*s))
                for s in struct.iter_unpack('<IBBHQQ', self.raw(section))]

    def expect(self, name, addr, section):
        sec = self[section]
        symbol = self.globals[name]
        require(symbol.section == self.by_name[section] and symbol.addr == addr
                and sec.addr <= addr < sec.addr + sec.size, f'wrong entry {name}')

    def dynamic_writes(self, first_space):
        # Follow the loader's PT_DYNAMIC pointers, not section names. Only
        # the platform may receive runtime writes. No REL, RELR or TEXTREL.
        d = self.dynamic
        load = self.mapping(d.addr, d.filesz, 6)
        require(load.offset + d.addr - load.addr == d.offset and d.filesz == d.memsz
                and d.offset + d.filesz <= load.offset + load.filesz, 'invalid dynamic mapping')
        tags = {}
        for tag, value in struct.iter_unpack('<QQ', span(self.data, d.offset, d.filesz)):
            if tag == 0:
                break
            if tag == 1:  # DT_NEEDED
                continue
            require(tag not in tags and tag not in (17, 18, 19, 22, 35, 36, 37),
                    'invalid or unsupported dynamic relocation format')
            tags[tag] = value
        else:
            raise ValueError('unterminated dynamic table')
        require(tags[9] == tags[11] == 24 and tags[20] == 7 and not tags[30] & 4, 'expected RELA')
        dynsym = self['.dynsym']
        require(tags[6] == dynsym.addr, 'dynamic symbol pointer mismatch')
        self.mapped_bytes(dynsym.addr, dynsym.size, dynsym.offset)
        symbols = self.symbols_in('.dynsym')
        for start, length in ((tags[7], tags[8]), (tags[23], tags[2])):
            for where, info, _ in struct.iter_unpack('<QQq', self.mapped_bytes(start, length)):
                kind = info & 0xffffffff
                require(kind in (5, 6, 7, 8), 'unexpected dynamic relocation type')
                size = symbols[info >> 32][1].size if kind == 5 else 8
                require(size and where + size <= first_space, 'dynamic relocation into Form storage')
                self.mapping(where, size, 6)

    def mapped_bytes(self, addr, length, expected=None):
        s = self.mapping(addr, length, 4)
        pos = s.offset + addr - s.addr
        require(pos + length <= s.offset + s.filesz and expected in (None, pos), 'dynamic extent')
        return span(self.data, pos, length)


def source_inventory(directory, pin):
    # Direct checkout inspection gets the same regular sibling files as a
    # build. A private snapshot must stand entirely on its own.
    if directory.resolve() == HERE:
        with tempfile.TemporaryDirectory() as tmp:
            staged = Path(tmp) / 'form'
            proof_sources.snapshot(staged)
            return source_inventory(staged, pin)
    profile = (directory / 'Profile.form').read_bytes()
    rows = profile.decode('ascii').splitlines()
    modules = [line.split()[1:] for line in rows if line.startswith('module ')]
    key, *names = pin.split()
    require(key == f'2:{sha256(profile).hexdigest()}:{rows[-1].split()[1]}'
            and rows[0] == 'architecture 2' and rows[-1].startswith('contract ')
            and names == [k for k, _ in modules] and not any(r.startswith('trust ') for r in rows),
            'source profile does not match admission')
    procs, strings, spaces = {}, {}, {}
    for stem, digest in modules:
        sources = linked.closure(directory, stem, digest)
        header, body = sources[-1].split('system implements Profile\n')
        # Only top-level mathematical declarations have indented continuation
        # lines here. Do not skip a block of executable code after a theorem.
        body = re.sub(r'(?m)^(?:def|theorem) [^\n]*(?:\n[ \t]+[^\n]*)*', '', body)
        sources[-1] = header + 'system implements Architecture\n' + body
        for proc in linked.module(sources, strings, spaces, False):
            require(proc.name not in procs, 'duplicate procedure')
            procs[proc.name] = proc
    expected = [(r[1], int(r[2])) for r in map(str.split, rows) if r and r[0] == 'proc']
    require(expected == [(p.name, len(p.args)) for p in procs.values()], 'inconsistent procedure order')
    return procs, strings, spaces


def globals_at(elf, strings, spaces):
    globals_ = {}
    data = b''.join(s + b'\0' for s in strings.values())
    require(len(data) <= elf.ro.size and elf.raw(elf.ro).endswith(data), 'literal bytes differ')
    pos = elf.ro.addr + elf.ro.size - len(data)
    for name, value in strings.items():
        elf.expect(name, pos, '.rodata')
        globals_[name] = pos
        pos += len(value) + 1
    pos = elf.globals[next(iter(spaces))].addr
    elf.dynamic_writes(pos)
    for name, size in spaces.items():
        pos = linked.align(pos, 4096)
        elf.expect(name, pos, '.bss')
        globals_[name] = pos
        pos += size
    require(pos == elf.bss.addr + elf.bss.size, 'incorrect zero-fill extent')
    return globals_


def relocations(elf, program, procs):
    # Retained static relocations are extra evidence. Reconstruct the complete
    # set of ordinary call/data sites independently from the parsed source.
    expected = {program.base + pc + 1: (4, f'fk_{arity}_{name}') for pc, name, arity in program.calls}
    for (proc, step), pc in program.sites.items():
        words = procs[proc].body[step].split()
        if words[1:3] == ['=', 'addr']:
            expected[program.base + pc + 3] = 2, words[3]
    section = elf['.rela.text']
    require(section.kind == 4 and section.stride == 24 and section.link == elf.by_name['.symtab']
            and section.info == elf.by_name['.text'], 'missing text relocation evidence')
    hosts = {}
    text = elf.raw(elf.code)
    for site, info, addend in struct.iter_unpack('<QQq', elf.raw(section)):
        name, symbol = elf.symbols[info >> 32]
        kind = info & 0xffffffff
        if site >= program.base:
            require(expected.pop(site, None) == (kind, name), f'unexpected relocation at {site:#x}')
        elif name in procs:
            offset = site - elf.code.addr
            require(kind == 4 and 0 < offset <= len(text) - 4 and text[offset - 1] in (0xe8, 0xe9),
                    f'wrong host transfer to {name}')
            hosts[site] = name
        else:
            continue
        require(addend == -4 and elf.globals[name] == symbol, f'bad relocation symbol {name}')
        delta, = struct.unpack('<i', span(text, site - elf.code.addr, 4))
        require(site + 4 + delta == symbol.addr, f'wrong relocated address for {name}')
    require(not expected, 'omitted Form relocation')
    require({'brFrameInit', 'brCommand', 'brDispatch', 'brSurfaceReady', 'brAssetReady',
             'brLayoutPass', 'brPng', 'brReadPng'} <= set(hosts.values()), 'missing host entry')
    return hosts


def check(image, directory=HERE, pin=None):
    if pin is None:
        pin = (directory / 'profile.pin').read_text()
    procs, strings, spaces = source_inventory(directory, pin)
    elf = Image(image)
    globals_ = globals_at(elf, strings, spaces)
    base = elf.globals[next(iter(procs))].addr
    require(elf.code.addr <= elf.entry < base < elf.code.addr + elf.code.size, 'invalid engine region')
    # Each subsequent entry must begin exactly where the previous definition
    # ends. Neither an alias symbol nor a retained relocation supplies a body.
    program = linked.Link(elf.raw(elf.code)[base - elf.code.addr:], base=base, start=0, raw={}, calls=())
    for p in procs.values():
        addr = base + program.pc
        elf.expect(p.name, addr, '.text')
        elf.expect(f'fk_{len(p.args)}_{p.name}', addr, '.text')
        program.check(p, globals_)
    program.finish(procs)
    program.hosts = relocations(elf, program, procs)
    return program
