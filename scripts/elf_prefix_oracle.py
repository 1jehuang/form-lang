"""Test-only byte comparison with docs/FORM-ELF.md, not a lowering proof."""
from pathlib import Path
import re
import struct


STUBS = Path(__file__).resolve().parents[1] / 'FormLang/ElfStubs.form'


def _put_stubs(prefix):
    # Only the literal dictionary, hFour rows and two hCat trees in ElfStubs.
    # elfLiteral takes the most significant nibble first. Names are just keys.
    source = STUBS.read_text()
    digits = dict(zip('zeroN h1 h2 ex3 h4 ex5 ex6 ex7 h8 ex9 exA exB exC exD exE exF'.split(),
                      '0123456789abcdef'))
    words = {}
    for key, args in re.findall(r'^def (x\w+) .*=> m (.+)$', source, re.M):
        nibbles = args.split()
        if len(nibbles) != 8:
            raise AssertionError(f'expected eight nibbles for {key}')
        words[key] = int(''.join(digits[n] for n in nibbles), 16)

    rows = {}
    for key, args in re.findall(r'^def (el[BT]\d+) .*=>\s+hFour (.+)$', source, re.M):
        cells = re.findall(r'\((x\w+) m\)', args)
        if len(cells) != 4:
            raise AssertionError(f'expected four cells for {key}')
        rows[key] = [words[cell] for cell in cells]

    # Read occurrences, not definitions: the trap repeats several rows.
    for name, offset, count in [('elfBootStub', 4096, 60), ('elfTrapStub', 6144, 200)]:
        tree = source.split(f'def {name} :', 1)[1].split('\ntheorem ', 1)[0]
        keys = re.findall(r'\((el[BT]\d+) m\)', tree)
        cells = [word for key in keys for word in rows[key]]
        if len(cells) != count:
            raise AssertionError(f'{name}: expected {count} cells, got {len(cells)}')
        struct.pack_into(f'<{count}I', prefix, offset, *cells)


def check_prefix(blob: bytes) -> None:
    """Compare all five pages, including padding. Only payload length is used."""
    prefix = bytearray(20480)
    if len(blob) < len(prefix):
        raise AssertionError(f'truncated ELF prefix: {len(blob)} bytes')

    # ElfHeader.elfEH and elfPH: a single load segment skips the header page.
    size = len(blob) - 4096
    ram = 0x80000000
    struct.pack_into('<16sHHIQQQI6H', prefix, 0, b'\x7fELF\x02\x01\x01',
                     2, 243, 1, ram, 64, 0, 0, 64, 56, 1, 64, 0, 0)
    struct.pack_into('<II6Q', prefix, 64, 1, 7, 4096, ram, ram, size, size, 4096)
    _put_stubs(prefix)

    # ElfTables and ElfPte: low cells with zero high halves. UART replaces
    # leaf slot 8 without shifting the remaining data mappings.
    struct.pack_into('<2Q', prefix, 8192 + 8, 0x20000801, 0x200000CF)
    struct.pack_into('<Q', prefix, 12288, 0x20000C01)
    for i in range(1, 64):
        struct.pack_into('<Q', prefix, 12288 + 8*i, 0x208800C7 + (i-1)*0x80000)
    for i in range(512):
        pte = 0x040000C7 if i == 8 else 0x200400C7 + i*0x400
        struct.pack_into('<Q', prefix, 16384 + 8*i, pte)

    for offset, expected in enumerate(prefix):
        if blob[offset] != expected:
            raise AssertionError(f'ELF byte {offset}: expected {expected:#04x}, got {blob[offset]:#04x}')
