"""Pinned Arch ICU 78, restricted to an English UTF-8 disposable guest."""
from hashlib import sha256
from pathlib import Path
import re
from tempfile import TemporaryDirectory

if __package__:
    from .guest_build import run
else:
    from guest_build import run

_SOURCE = 'd72003b08760852bee4c80cff32c1e6248ae6b1fda5bd313482733a4d5e70dc9'
_PACKAGE = '4126d46ee9aec2566939e3dce196d1bf41d2f6d16576356c2cba982072cf76c6'
_INVENTORY = 'b611cdb367b137db35b219c05e4ff62bf7cce48c244175c86dfde058d9780079'
_DAT = 'icudt78l.dat'
_SONAME = 'libicudata.so.78'
_GROUPS = ('', 'coll/', 'brkitr/', 'curr/', 'lang/', 'rbnf/', 'region/', 'unit/', 'zone/')
_KEEP = re.compile(
    r'(?:(?:brkitr|coll|curr|lang|rbnf|region|unit|zone)/)?'
    r'(?:root|pool|en|en_US|en_US_POSIX)\.res|brkitr/.*\.(?:brk|dict)|'
    r'coll/ucadata\.icu|(?:cnvalias|uemoji|ulayout)\.icu|[a-z_0-9]+\.nrm|'
    r'[a-zA-Z0-9]{5,}\.res')


def _require(ok, what):
    if not ok:
        raise ValueError('unexpected ICU 78 ' + what)


def _data(d, name):
    # Match the sole .dynsym definition to the entire read-only data section.
    meta = run(d, 'readelf', '-W', '-l', '-d', '--dyn-syms', name).decode('ascii')
    tags = set(re.findall(r'^\s*0x\w+ \((\w+)\)', meta, re.M))
    loads = [s.split() for s in meta.splitlines() if s.strip().startswith('LOAD ')]
    _require(tags <= {'SONAME', 'HASH', 'GNU_HASH', 'SYMBOLIC', 'STRTAB', 'SYMTAB',
                      'STRSZ', 'SYMENT', 'FLAGS', 'FLAGS_1', 'NULL'} and
             f'Library soname: [{_SONAME}]' in meta and 'INTERP' not in meta and
             'Entry point 0x0\n' in meta and len(loads) == 2 and
             [row[6:-1] for row in loads] == [['R'], ['RW']] and
             not re.search(r'\s[RWE]*E\s+0x', meta), 'loader metadata')
    sym = re.search(r'^\s*1: (\w+)\s+(\w+) OBJECT\s+GLOBAL DEFAULT\s+(\d+) icudt78_dat$',
                    meta, re.M)
    _require(sym and "'.dynsym' contains 2 entries:" in meta, 'export')
    sections = run(d, 'readelf', '-WS', name).decode('ascii')
    ro = re.search(r'\[\s*(\d+)\] \.rodata\s+PROGBITS\s+(\w+) (\w+) (\w+) 00\s+A\s+', sections)
    _require(ro and ro[1] == sym[3] and int(ro[2], 16) == int(sym[1], 16) == 4096
             and int(ro[3], 16) == 4096 and int(ro[4], 16) == int(sym[2], 0)
             and int(loads[0][1], 16) == int(loads[0][2], 16) == 0
             and int(loads[0][4], 16) >= 4096 + int(sym[2], 0), 'mapping')
    return (d / name).read_bytes()[4096:4096 + int(sym[2], 0)]


def _indexes(d):
    # Replace distro indexes rather than advertising removed locales.
    for name, locales, groups in [('full', 'root en en_US en_US_POSIX', _GROUPS[:3]),
                                  ('short', 'root en', _GROUPS[3:])]:
        entries = ' '.join(loc + ' { "" }' for loc in locales.split())
        (d / (name + '.txt')).write_text(
            'res_index:table(nofallback) { InstalledLocales { ' + entries + ' } }\n')
        for group in groups:
            if group:
                (d / group).mkdir()
        run(d, 'genrb', '-d', groups[0] or '.', name + '.txt')
        index = (d / groups[0] / 'res_index.res').read_bytes()
        for group in groups[1:]:
            (d / group / 'res_index.res').write_bytes(index)
    (d / 'add.txt').write_text(''.join(g + 'res_index.res\n' for g in _GROUPS))


def english(work, source: bytes) -> bytes:
    """Caller enforces root-owned package custody. Fail closed on distro drift."""
    _require(sha256(source).hexdigest() == _SOURCE, 'distribution file')
    with TemporaryDirectory(dir=Path(work).resolve()) as tmp:
        d = Path(tmp)
        (d / 'orig').write_bytes(source)
        (d / _DAT).write_bytes(_data(d, 'orig'))
        items = run(d, 'icupkg', '-l', _DAT).decode('ascii').splitlines()
        _require(len(set(items)) == len(items) == 4305, 'source inventory')
        removed = sorted(i for i in items if not _KEEP.fullmatch(i))
        (d / 'remove.txt').write_text('\n'.join(removed) + '\n')
        _indexes(d)
        (d / 'reduced').mkdir()
        target = 'reduced/' + _DAT
        run(d, 'icupkg', '-r', 'remove.txt', '-a', 'add.txt', _DAT, target)
        inventory = run(d, 'icupkg', '-l', target)
        package = (d / target).read_bytes()
        _require(sha256(inventory).hexdigest() == _INVENTORY and
                 sha256(package).hexdigest() == _PACKAGE, '85-item English package')
        (d / 'data.s').write_text('''.section .rodata,"a",@progbits
.balign 16
.globl icudt78_dat
.type icudt78_dat,@object
icudt78_dat:
.incbin "reduced/icudt78l.dat"
.size icudt78_dat,.-icudt78_dat
''')
        run(d, 'as', '-o', 'data.o', 'data.s')
        run(d, 'ld', '-shared', '-z', 'noexecstack', '-z', 'relro', '-z', 'now',
            '-soname', _SONAME, '-o', 'out', 'data.o')
        result = (d / 'out').read_bytes()
        _require(len(result) <= 7 << 20 and _data(d, 'out') == package, 'linked data')
        return result
