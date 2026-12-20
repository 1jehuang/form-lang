"""Cross-check the pinned paired ELF exports against the Form registry.

The registry is FormLang/KPagesInventory.form (port of the retired
scripts/PairedInventory.lean). `form --check` proves its rows are the
generated blocks (kp_linked), the role order and offsets (kp_offsets_ok) and
three sizes (kp_row0..2). `form --eval` then reads kp_table and kp_pinned and
requires them equal (the six kadmission sizes are observed, not proved).

This is a build-time drift guard. It does not discover indirect branches,
local assembly targets, or prove the external readelf implementation.
"""
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
MODULE = 'KPagesInventory'
TOKEN = re.compile(r'\(|\)|[A-Za-z0-9_]+')
OPS = {'kdispatch': 'dispatch', 'kfinish': 'finish', 'kreserve': 'reserve'}
LANES = {'no': 0, 'yes': 1}
FIXED_ROLES = {'rdispatch': 'form_dispatch', 'rinvoke': 'form_invoke', 'rreset': 'form_reset'}


def parse(text):
    stack = [[]]
    for tok in TOKEN.findall(text):
        if tok == '(':
            stack.append([])
        elif tok == ')':
            if len(stack) < 2:
                raise ValueError('unbalanced form --eval output')
            done = stack.pop()
            stack[-1].append(done)
        else:
            stack[-1].append(tok)
    if len(stack) != 1 or len(stack[0]) != 1:
        raise ValueError('trailing form --eval output')
    return stack[0][0]


def numeral(term):
    if term == 'nz':
        return 0
    if not isinstance(term, list) or len(term) != 2 or term[0] not in ('n0', 'n1'):
        raise ValueError('invalid numeral')
    if term[1] == 'nz' and term[0] == 'n0':
        raise ValueError('non-canonical numeral')
    return 2 * numeral(term[1]) + (term[0] == 'n1')


def symbol(role):
    if isinstance(role, str) and role in FIXED_ROLES:
        return FIXED_ROLES[role]
    if (isinstance(role, list) and len(role) == 3 and role[0] == 'raccount'
            and role[1] in LANES and role[2] in OPS):
        return f'kadmission_{LANES[role[1]]}_0_{OPS[role[2]]}'
    raise ValueError('invalid role')


def rows(term):
    out = []
    while term != ['nilL', ['Prod', 'Role', ['Prod', 'N', 'N']]]:
        if not (isinstance(term, list) and len(term) == 4 and term[0] == 'consL'):
            raise ValueError('invalid registry list')
        row = term[2]
        if not (len(row) == 5 and row[0] == 'pair' and len(row[4]) == 5 and row[4][0] == 'pair'):
            raise ValueError('invalid registry row')
        out.append((symbol(row[3]), numeral(row[4][3]), numeral(row[4][4])))
        term = term[3]
    return out


def form(*args):
    return subprocess.run([str(ROOT/'form'), *map(str, args)], capture_output=True, text=True)


def inventory(mutation=None):
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as tmp:
        # Other agents' scratch files may vanish between glob and copy.
        for src in (ROOT/'FormLang').glob('*.form'):
            try:
                shutil.copy(src, tmp)
            except FileNotFoundError:
                pass
        module = Path(tmp)/f'{MODULE}.form'
        if mutation is not None:
            text = module.read_text(encoding='ascii')
            old, new = mutation
            if text.count(old) != 1:
                raise RuntimeError('mutation site not found')
            module.write_text(text.replace(old, new), encoding='ascii')
        r = form('--check', module)
        if r.returncode != 0:
            raise ValueError('Form registry rejected: ' + r.stderr.strip())
        tables = []
        for name in ('kp_table', 'kp_pinned'):
            r = form('--eval', module, name)
            if r.returncode != 0:
                raise ValueError(f'form --eval {name} failed: ' + r.stderr.strip())
            tables.append(rows(parse(r.stdout)))
    if tables[0] != tables[1]:
        raise ValueError('generated registry differs from the pinned table')
    expected = {}
    for name, offset, size in tables[0]:
        if name in expected or size <= 0:
            raise ValueError('invalid procedure registry')
        expected[name] = (offset, size)
    if not expected:
        raise ValueError('empty procedure registry')
    return expected


def verify(image, expected):
    report = subprocess.check_output(['readelf', '-Wls', image], text=True, env={**os.environ, 'LC_ALL': 'C'})
    loads, symbols = [], {}
    for line in report.splitlines():
        row = line.split()
        if not row:
            continue
        if row[0] == 'LOAD':
            off, va, pa, filesz, memsz = (int(v, 16) for v in row[1:6])
            loads.append((off, va, pa, filesz, memsz, row[6:-1]))
        elif len(row) >= 8 and row[0].endswith(':') and row[4] in ('GLOBAL', 'WEAK'):
            if row[6] == 'UND':
                raise ValueError('undefined external symbol')
            name = row[7]
            if name in symbols:
                raise ValueError('duplicate external symbol')
            symbols[name] = (int(row[1], 16), int(row[2]), row[3])
    # Exhaust the entire external inventory, including non-FUNC assembly and data.
    fixed = {'_start': 0x100010, 'stackA': 0x108000, 'stackB': 0x112000,
             'dataA': 0x107000, 'dataB': 0x111000}
    if set(symbols) != set(expected) | set(fixed):
        raise ValueError('unexpected external inventory')
    for name, addr in fixed.items():
        if symbols[name] != (addr, 0, 'NOTYPE'):
            raise ValueError(f'changed fixed export: {name}')
    for name, (offset, size) in expected.items():
        addr, actual, kind = symbols[name]
        covering = [load for load in loads if any(start < addr+size and addr < start+load[4]
                                                   for start in load[1:3])]
        if kind != 'FUNC' or actual != size or len(covering) != 1:
            raise ValueError(f'invalid function: {name}')
        off, va, pa, filesz, memsz, flags = covering[0]
        if (va != pa or flags != ['R', 'E'] or off+addr-va != offset or
                not va <= addr < addr+size <= va+filesz <= va+memsz):
            raise ValueError(f'wrong executable placement: {name}')


def lit(n):
    return 'nz' if n == 0 else f'(n{n & 1} {lit(n >> 1)})'


# DATA mutants of the pinned table: each must be rejected, the proved rows at
# the named declaration and the observed kadmission size by the comparison.
DATA_MUTANTS = [
    ('dispatch size', f'kp_p0 : KPRow := kp_mk rdispatch {lit(0x1640)} {lit(73)}',
     f'kp_p0 : KPRow := kp_mk rdispatch {lit(0x1640)} {lit(75)}', 'declaration kp_row0 failed'),
    ('kadmission offset', f'kp_p5 : KPRow := kp_mk (raccount no kfinish) {lit(0x18000)}',
     f'kp_p5 : KPRow := kp_mk (raccount no kfinish) {lit(0x18010)}', 'declaration kp_offsets_ok failed'),
    ('kadmission size', f'kp_p3 : KPRow := kp_mk (raccount no kdispatch) {lit(0x1690)} {lit(777)}',
     f'kp_p3 : KPRow := kp_mk (raccount no kdispatch) {lit(0x1690)} {lit(779)}',
     'generated registry differs from the pinned table'),
]


def data_mutants():
    for name, old, new, message in DATA_MUTANTS:
        try:
            inventory((old, new))
        except ValueError as error:
            if message not in str(error):
                raise
        else:
            raise RuntimeError(f'unchecked registry mutation: {name}')


if __name__ == '__main__':
    image = Path(sys.argv[1]).resolve()
    expected = inventory()
    verify(image, expected)
    with tempfile.TemporaryDirectory() as directory:
        for option, value in [('--add-symbol', 'unexpected=.text:0,global,function'),
                              ('--strip-symbol', 'form_dispatch'),
                              ('--redefine-sym', 'form_reset=unexpected')]:
            candidate = Path(directory)/'mutant.elf'
            subprocess.run(['objcopy', option, value, image, candidate], check=True)
            try:
                verify(candidate, expected)
            except ValueError as error:
                if str(error) != 'unexpected external inventory':
                    raise
            else:
                raise RuntimeError(f'unchecked inventory mutation: {value}')
    data_mutants()
    print(f'PASS: {len(expected)} registered SERVICE functions, fixed exports, three inventory '
          f'and {len(DATA_MUTANTS)} registry data mutations')
