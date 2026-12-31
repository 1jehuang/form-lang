"""Independent translation check for the Linux application supervisor.

Read .form sources, never compiler-generated assembly, relocations or disassembly.
Walk the *loaded* bytes in order. The ELF symbol table is deliberately ignored:
a target is justified by reaching the corresponding definition, not by a label in
the file being checked. This is a regression oracle, not a proof of x86 semantics.
"""
from dataclasses import dataclass
from hashlib import sha256
import operator
from pathlib import Path
import re
import struct


HERE = Path(__file__).resolve().parent
IMAGE = HERE.parents[1] / '.lake/serverless/form-kernel.elf'
TEXT = 0x100000
# Entry.form includes the boot code, trap paths and remaining primitive bodies.
# These are an explicit trust boundary, not ordinary procedure translations.
ENTRY_END = 0x6cf
ENTRY_SHA = '217eec0e21473f60ad1298f4dd48db3184ca0c35658a34c763a8cd8a265ff17e'
RAW = {
    'kEnter': (1, 0x4d1), 'kCopy': (3, 0x5a2), 'kFill': (3, 0x5a8),
    'putByte': (1, 0x5b0), 'burstBytes': (1, 0x5c1), 'debugBytes': (3, 0x5c6),
    'kHalt': (1, 0x5de), 'kIdle': (0, 0x604), 'kSetGS': (1, 0x608),
    'kGetGS': (0, 0x60f), 'kSetFS': (1, 0x618), 'kGetFS': (0, 0x629),
    'kClock': (0, 0x632), 'readFault': (0, 0x63c), 'kRoot': (0, 0x640),
    'kInvalidate': (1, 0x644), 'kPrefix': (3, 0x648), 'kSetWords': (3, 0x65d),
    'kSwitch': (1, 0x667), 'kSaveFP': (1, 0x66b), 'kLoadFP': (1, 0x670),
    'getEntropy': (2, 0x675), 'wallRead': (1, 0x6b8),
    'kbdStatus': (0, 0x6bf), 'kbdData': (0, 0x6c7),
}


def require(test, reason):
    if not test:
        raise ValueError(reason)


def align(n, width):
    return (n + width - 1) // width * width


def closure(directory, root, pin):
    # Form requests missing imports in batches. Each pass traverses the
    # already available graph in dependency order; it cannot descend into
    # a newly requested file until the next pass. A transitive dependency
    # may already be a direct import, so this isn't a FIFO graph walk.
    files, imports = {}, {}
    h = sha256()

    def request(name):
        if name in seen:
            return
        seen.add(name)
        if name in files:
            for dep in imports[name]:
                request(dep)
            return
        require(re.fullmatch(r'\w+', name), 'invalid module name')
        raw = (directory / (name + '.form')).read_bytes()
        h.update(name.encode() + b'\0' + raw + b'\0')
        files[name] = raw.decode('utf-8')
        imports[name] = re.findall(r'(?m)^import (\w+)$', files[name])

    while True:
        count = len(files)
        seen = set()
        request(root)
        if len(files) == count:
            break
    require(h.hexdigest() == pin, f'{root}: closure differs')
    seen = set()

    def visit(name):
        if name not in seen:
            seen.add(name)
            for dep in imports[name]:
                yield from visit(dep)
            yield files[name]

    return list(visit(root))


def literal(word, constants):
    if word in constants:
        return constants[word]
    n = int(word, 0)
    require(0 <= n < 2**64, f'invalid word {word}')
    return n


@dataclass
class Proc:
    name: str
    args: list[str]
    slots: list[str]
    body: list[str]
    constants: dict[str, int]


def procedure(name, args, locals_, body, constants):
    slots = args + locals_
    require(len(args) <= 6 and len(slots) <= 120 and len(slots) == len(set(slots)), name)
    return Proc(name, args, slots, body, constants.copy())


def layout(kind, desc, constants):
    header, fields = desc.split(' where ')
    name, *origin = header.split()
    offset, widest = (int(origin[1]) if origin else 0), 1
    for field in fields.split(';'):
        key, _, n = field.split()
        width = int(n)
        stem = name + '_' + key
        if kind == 'bitlayout':
            constants[stem + '_mask'] = ((1 << width) - 1) << offset
            constants[stem + '_width'] = width
        else:
            offset = align(offset, width)
            widest = max(widest, width)
        constants[stem] = offset
        offset += width
    constants[name + '_size'] = align(offset, widest)


def generated(kind, desc, constants, strings):
    header, fields = desc.split(' where ')
    name, *args = header.split()
    rows = [line.strip() for line in fields.split(';')]
    if kind == 'word':
        return procedure(name, args, [x.split()[0] for x in rows[:-1]], rows, constants)
    if kind == 'policy':
        bits = sum(1 << int(key) for key in rows)
        body = ['if key >= 64 goto miss', f'x = {bits}', 'x = x >> key', 'x = x & 1']
    else:
        table = bytearray(b'0' * 512)
        for code, row in enumerate(rows, 1):
            group, _, *keys = row.split()
            constants[name + '_' + group] = code
            for key in map(int, keys):
                require(table[key] == 48, 'duplicate dispatch key')
                table[key] += code
        strings[name + '_Table'] = bytes(table)
        body = ['if key >= 512 goto miss', f'x = addr {name}_Table',
                'x = x + key', 'x = load8 x', 'x = x - 48']
    return procedure(name, ['key'], ['x'], body + ['return x', 'miss:', 'return 0'], constants)


def module(sources, strings, spaces, entry):
    """Only the executable grammar used here. Fail on unsupported program lines."""
    constants = {}
    for source in sources:
        header = source.partition('system implements Architecture\n')[0]
        clean = re.sub(r'(?m)#.*$', '', header)
        for decl in re.finditer(r'(?m)^(layout|bitlayout|word|policy|dispatch|mask) (\w+.*(?:\n[ \t]+.*)*)', clean):
            kind, desc = decl[1], ' '.join(decl[2].split())
            if kind in ('layout', 'bitlayout'):
                layout(kind, desc, constants)
            elif kind == 'mask':
                define(desc, constants)
            else:
                yield generated(kind, desc, constants, strings)
    require(sources[-1].count('system implements Architecture\n') == 1, 'missing architecture')
    executable = sources[-1].split('system implements Architecture\n')[1]
    lines = iter(filter(None, (s.partition('#')[0].strip() for s in executable.splitlines())))
    for line in lines:
        kind, _, desc = line.partition(' ')
        if kind == 'machine' and entry:
            continue
        if kind == 'const':
            define(desc, constants)
        elif kind == 'string':
            m = re.fullmatch(r'(\w+) "([^"\\]*)"', desc)
            require(m and m[1] not in strings, f'unsupported string: {line}')
            strings[m[1]] = m[2].encode('ascii')
        elif kind == 'space':
            name, size = desc.split()
            require(name not in spaces, f'duplicate space {name}')
            spaces[name] = int(size)
        elif kind == 'proc' and not entry:
            name, *args = desc.split()
            locals_, body = [], []
            for stmt in lines:
                if stmt == 'end':
                    break
                if not body and stmt.startswith('local '):
                    locals_.extend(stmt.split()[1:])
                else:
                    body.append(stmt)
            else:
                raise ValueError(f'{name}: missing end')
            yield procedure(name, args, locals_, body, constants)
        else:
            raise ValueError(f'unexpected executable line: {line}')


def define(desc, constants):
    name, left, *rest = desc.split()
    value = literal(left, constants)
    if rest:
        op, right = rest
        value = {'|': operator.or_, '^': operator.xor, '&': operator.and_}[op](value, literal(right, constants))
    constants[name] = value


def inventory(directory):
    profile = (directory / 'Architecture.form').read_bytes()
    rows = profile.decode('ascii').splitlines()
    require(rows[0] == 'architecture 2', 'wrong architecture')
    modules = [row.split()[1:] for row in rows if row.startswith('module ')]
    contract = re.fullmatch(r'contract ([0-9a-f]{64})', rows[-1])
    require(contract and sum(row.startswith('contract ') for row in rows) == 1,
            'expected one terminal architecture contract')
    spec = '2:' + sha256(profile).hexdigest() + ':' + contract[1] + ' ' + ' '.join(
        name for name, _ in modules)
    require(f'string modules "{spec}"' in (directory / 'Build.form').read_text().splitlines(),
            'builder does not require this profile and order')
    procs, strings, spaces = {}, {}, {}
    for name, pin in modules:
        for p in module(closure(directory, name, pin), strings, spaces, name == 'Entry'):
            require(p.name not in procs, f'duplicate body {p.name}')
            procs[p.name] = p
    for tag, expected in [('proc', {k: len(p.args) for k, p in procs.items()}),
                          ('trust', {k: n for k, (n, _) in RAW.items()})]:
        records = [line.split() for line in rows if line.startswith(tag + ' ')]
        require(len(records) == len(expected) and {r[1]: int(r[2]) for r in records} == expected,
                f'{tag} inventory or arity mismatch')
    return procs, strings, spaces

# SysV integer argument register numbers (RDI, RSI, RDX, RCX, R8, R9).
ARGS = (7, 6, 2, 1, 8, 9)
CONDITION = {'==': 4, '!=': 5, '<': 2, '>': 7, '<=': 6, '>=': 3}
BINARY = {'+': '4801c8', '-%': '4829c8', '-': '31d24829c8480f42c2', '*': '480fafc1',
          '/': '31d248f7f1', '%': '31d248f7f14889d0', '&': '4821c8', '|': '4809c8',
          '^': '4831c8', '<<': '48d3e0', '>>': '48d3e8'}
MEMORY = {'load8': '480fb6', 'load16': '480fb7', 'load32': '8b', 'load64': '488b',
          'store8': '88', 'store16': '6689', 'store32': '89', 'store64': '4889'}


def modrm(reg, base, disp):
    """No SIB in these templates. Distinguish [rax] from rbp's mandatory displacement."""
    low = ((reg & 7) << 3) | base
    if disp == 0 and base == 0:
        return bytes([low])
    if -128 <= disp < 128:
        return struct.pack('<Bb', 0x40 | low, disp)
    return struct.pack('<Bi', 0x80 | low, disp)


class Link:
    def __init__(self, text, *, base=TEXT, start=ENTRY_END, raw=RAW,
                 calls=((0x206, 'kernelStart', 1), (0x4b8, 'kernelTrap', 1))):
        # An ordinary-only system can supply an empty initial map and
        # check the entire region rather than assuming a kernel prelude.
        self.text = text
        self.base = base
        self.raw = raw
        self.pc = start
        self.starts = {name: off for name, (_, off) in raw.items()}
        self.calls = list(calls)
        self.labels = {}
        self.branches = []
        self.sites = {}

    def take(self, code):
        actual = self.text[self.pc:self.pc + len(code)]
        require(actual == code, f'{self.base + self.pc:#x}: wanted {code.hex()}, found {actual.hex()}')
        self.pc += len(code)

    def home(self, slot, reg, store=False):
        offset = -8 * (1 + self.proc.slots.index(slot))
        self.take(bytes([0x4c if reg >= 8 else 0x48, 0x89 if store else 0x8b]) + modrm(reg, 5, offset))

    def operand(self, word, reg):
        if word in self.proc.slots:
            self.home(word, reg)
            return
        n = literal(word, self.proc.constants)
        if n < 2**31 or n >= 2**64 - 2**31:
            self.take(struct.pack('<BBBI', 0x49 if reg >= 8 else 0x48, 0xc7, 0xc0 | (reg & 7), n & 0xffffffff))
        else:
            self.take(struct.pack('<BBQ', 0x49 if reg >= 8 else 0x48, 0xb8 | (reg & 7), n))

    def branch(self, label, op=None):
        # Either relaxation is admissible. Check both its condition and its
        # signed displacement against the instruction boundary for the label.
        short = bytes([0xeb if op is None else 0x70 | CONDITION[op]])
        near = b'\xe9' if op is None else bytes([0x0f, 0x80 | CONDITION[op]])
        small = self.text.startswith(short, self.pc)
        self.take(short if small else near)
        offset, = struct.unpack_from('<b' if small else '<i', self.text, self.pc)
        self.pc += 1 if small else 4
        self.branches.append((label, self.pc + offset))

    def statement(self, stmt, globals_):
        fields = stmt.split()
        if len(fields) == 1 and stmt.endswith(':'):
            require(stmt[:-1] not in self.labels, 'duplicate label')
            self.labels[stmt[:-1]] = self.pc
            return
        if fields[0] == 'goto':
            _, target = fields
            self.branch(target)
            return
        if fields[0] == 'if':
            _, a, op, b, goto, target = fields
            require(goto == 'goto', stmt)
            self.operand(a, 0)
            self.operand(b, 1)
            self.take(bytes.fromhex('4839c8'))
            self.branch(target, op)
            return
        if fields[0] == 'return':
            _, value = fields
            self.operand(value, 0)
            self.take(b'\xc9\xc3')
            return
        dst = None
        if fields[1] == '=':
            dst, _, *fields = fields
        op, *args = fields
        if not args:
            self.operand(op, 0)
        elif op == 'call':
            callee, *params = args
            for value, reg in zip(params, ARGS):
                self.operand(value, reg)
            self.calls.append((self.pc, callee, len(params)))
            self.take(b'\xe8')
            self.pc += 4  # resolved after all definitions are known
            if dst is None:
                return
        elif op == 'addr' and len(args) == 1:
            address = globals_[args[0]]
            self.take(b'\x48\x8d\x05' + struct.pack('<i', address - self.base - self.pc - 7))
        elif len(args) == 2 and args[0] in BINARY:
            self.operand(op, 0)
            self.operand(args[1], 1)
            self.take(bytes.fromhex(BINARY[args[0]]))
        elif op in MEMORY:
            store = op.startswith('store')
            require(store == (dst is None), stmt)
            self.operand(args[0], 0)
            if store:
                self.operand(args[1], 1)
            offset = args[2 if store else 1:]
            require(len(offset) <= 1, stmt)
            disp = literal(offset[0], self.proc.constants) if offset else 0
            self.take(bytes.fromhex(MEMORY[op]) + modrm(int(store), 0, disp))
            if store:
                return
        else:
            raise ValueError(f'unhandled statement {stmt}')
        self.home(dst, 0, store=True)

    def check(self, p, globals_):
        self.proc = p
        require(p.name not in self.starts, 'duplicate procedure')
        self.starts[p.name] = self.pc
        self.labels.clear()
        self.branches.clear()
        self.take(b'\x55\x48\x89\xe5')
        size = align(8 * len(p.slots), 16)
        if size:
            self.take(bytes([0x48, 0x83, 0xec, size]) if size < 128
                      else b'\x48\x81\xec' + struct.pack('<I', size))
        for name, reg in zip(p.args, ARGS):
            self.home(name, reg, store=True)
        for idx, stmt in enumerate(p.body):
            self.sites[p.name, idx] = self.pc
            try:
                self.statement(stmt, globals_)
            except (KeyError, ValueError, IndexError, struct.error) as e:
                raise ValueError(f'{p.name}: {stmt}: {e}') from e
        for name, target in self.branches:
            require(target < self.pc and self.labels.get(name) == target, f'{p.name}: bad branch to {name}')

    def finish(self, procs):
        require(self.pc == len(self.text), 'unaccounted executable bytes')
        for site, callee, n in self.calls:
            arity = self.raw[callee][0] if callee in self.raw else len(procs[callee].args)
            call = b'\xe8' + struct.pack('<i', self.starts[callee] - site - 5)
            require(arity == n and self.text.startswith(call, site), f'wrong call to {callee} at {self.base+site:#x}')


def literal_calls(procs, strings):
    """Require a literal definition on every path into each call to kPuts.

    The caller's private stack slots survive calls, and the mapped strings
    must stay immutable. Trace assignments backwards, including back edges.
    No assumption about which branch is taken is needed.
    """
    scan = procs['kPuts']
    require(scan.args == ['p'] and scan.body == [
        'again:', 'ch = load8 p', 'if ch == 0 goto done', 'call putByte ch',
        'p = p + 1', 'goto again', 'done:', 'return 0'], 'unreviewed kPuts loop')
    definitions = {}
    for p in procs.values():
        calls = [i for i, s in enumerate(p.body) if 'call kPuts' in s]
        if not calls:
            continue
        labels = {s[:-1]: i for i, s in enumerate(p.body) if s.endswith(':')}
        preds = [[] for _ in p.body]
        for i, s in enumerate(p.body):
            words = s.split()
            if words[0] in ('if', 'goto'):
                preds[labels[words[-1]]].append(i)
            if words[0] not in ('return', 'goto'):
                preds[i+1].append(i)
        for site in calls:
            slot = p.body[site].split()[-1]
            work, seen, reaches = [site], set(), {}
            while work:
                node = work.pop()
                if node in seen:
                    continue
                seen.add(node)
                require(node > 0 and preds[node], f'{p.name}: unbound string')
                for prev in preds[node]:
                    stmt = p.body[prev].split()
                    if stmt[:2] != [slot, '=']:
                        work.append(prev)
                        continue
                    require(len(stmt) == 4 and stmt[2] == 'addr' and stmt[3] in strings,
                            f'{p.name}: kPuts needs a read-only literal')
                    reaches[prev] = stmt[3]
            require(reaches, f'{p.name}: no literal for kPuts')
            definitions[p.name, site] = reaches
    return definitions


def commitment(image, segments, length, directory):
    """Same transfer boundary as check-link.sh, computed from source lengths."""
    h = sha256((directory / 'Architecture.form').read_bytes())
    for i, segment in enumerate(segments):
        values = list(segment)
        if i == 1:
            values[4:6] = [length, length]
        h.update((' '.join(map(str, values)) + '\n').encode('ascii'))
        h.update(image[values[1]:values[1] + values[4]])
    return h.hexdigest()


def check(image, directory=HERE):
    """In addition to Seal.form, account for the complete RX segment and named data."""
    procs, strings, spaces = inventory(directory)
    require(image[:7] == b'\x7fELF\x01\x01\x01' and struct.unpack_from('<II', image, 24) == (TEXT+12, 52),
            'not a supervisor ELF')
    segments = [struct.unpack_from('<8I', image, 52 + i * 32) for i in range(1, 4)]
    for (kind, offset, va, pa, files, mem, flags, alignment), perm in zip(segments, [5, 4, 6]):
        require(kind == 1 and va == pa and files <= mem and flags == perm and alignment == 4096
                and offset + files <= len(image), 'bad segment')
    _, off, va, _, size, mem, _, _ = segments[0]
    require((off, va, size) == (0x1000, TEXT, mem), 'bad text')
    text = image[off:off + size]
    require(sha256(text[:ENTRY_END]).hexdigest() == ENTRY_SHA, 'unreviewed raw entry bytes')
    _, ro_off, ro, _, ro_len, ro_mem, _, _ = segments[1]
    _, rw_off, rw, _, rw_len, rw_mem, _, _ = segments[2]
    require(ro == align(TEXT + size, 4096) and ro_mem == ro_len and rw == align(ro + ro_len, 4096),
            'bad placement')
    # Match every source string including generated dispatch keys and NULs.
    globals_ = {'__fk_ro': ro, '__fk_rw': rw}
    cursor = 0
    for name, value in strings.items():
        globals_[name] = ro + cursor
        cursor += len(value) + 1
        require(cursor <= ro_len and image.startswith(value + b'\0', ro_off + globals_[name] - ro),
                f'wrong literal {name}')
    literal_bytes = cursor
    # GDT and descriptor pointers, then TSS (104 B) and IDT (33 gates) in BSS.
    descriptor = bytes.fromhex('0000000000000000 ffff0000009aaf00 ffff00000092cf00 '
                               'ffff000000f2cf00 ffff000000faaf00 6700000000890000 0000000000000000')
    bss = align(rw + rw_len, 4096)
    idt = align(bss + 104, 16)
    data = descriptor + struct.pack('<HQHQIQ', len(descriptor)-1, rw, 33*16-1, idt, 0x1f80, 0)
    require(image[rw_off:rw_off+rw_len] == data, 'bad boot data')
    cursor = idt + 33 * 16
    for name, size in spaces.items():
        globals_[name] = align(cursor, 4096)
        cursor = globals_[name] + size
    require(cursor == rw + rw_mem, 'bad zero-fill span')
    link = Link(text)
    for p in procs.values():
        link.check(p, globals_)
    link.finish(procs)
    # Carry *each* reaching definition through the join, not only the longest
    # permitted length. PCs point at the LEA and the argument MOV respectively.
    link.bounds, link.print_sites = {}, []
    for use, reaches in literal_calls(procs, strings).items():
        link.bounds[use] = max(len(strings[name]) + 1 for name in reaches.values())
        for stmt, name in sorted(reaches.items()):
            link.print_sites.append((link.sites[use[0], stmt], link.sites[use],
                                     globals_[name], strings[name]))
    require({use + 4 for _, use, _, _ in link.print_sites} ==
            {pc for pc, target, _ in link.calls if target == 'kPuts'}, 'incomplete print sites')
    link.digest = commitment(image, segments, literal_bytes, directory)
    return link


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--print-sites', action='store_true', help='emit linked origins for the Form print checks')
    cli.add_argument('image', nargs='?', default=IMAGE, type=Path)
    args = cli.parse_args()
    result = check(args.image.read_bytes())
    require((HERE / 'linked.sha256').read_text() == result.digest + '  -\n',
            f'source and linked image matched but pin differs: {result.digest}')
    if args.print_sites:
        for define, use, ptr, value in result.print_sites:
            print(define, use, ptr, *value)
        raise SystemExit(0)
    print(f'{len(result.starts)-len(RAW)} procedures, {len(result.calls)} call sites, '
          f'{result.pc-ENTRY_END} translated bytes, {ENTRY_END} trusted entry bytes, '
          f'{len(result.bounds)} literal scans (at most {max(result.bounds.values())} reads)')
