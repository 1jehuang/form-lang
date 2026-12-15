"""Recreate the register frontend from itself, using the freshly rebuilt Sys compiler."""
import importlib
import os
from pathlib import Path
import struct
import sys
import tempfile

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]


def check_translation(compiler, assembler):
    # A fixed point alone can't detect an optimizer consistently rewriting
    # every generation. Check independent records and bytes, not just results.
    source = b'''registers x y
x = x
y = 3 + 4
goto done
y = 3000
done:
y = x + x
'''
    assembly = native.assemble(source, assembler)
    elf, image = native.compile_bytes(assembly, compiler, 'elf', need_image=True)
    rows = [
        (0, 2, 0, 0), (1, 0, 0, 2),                # self-copy
        (0, 2, 3, 0), (0, 3, 4, 0), (1, 1, 2, 3),  # overwritten, not folded
        (7, 0, 2, 0), (0, 1, 3000, 0),             # skip one two-word literal
        (1, 1, 0, 0),
    ]
    if image != b''.join(struct.pack('<4Q', *row) for row in rows):
        sys.exit('unexpected scalar Form records or scratch registers')
    words = [
        0x00000393, 0x007282b3,              # addi x7,x0,0; add x5,x5,x7
        0x00300393, 0x00400413, 0x00838333,  # 3 and 4, then add x6,x7,x8
        0x00c0006f, 0x00001337, 0xbb83031b,  # jal x0,+12; lui and addiw
        0x00528333, 0x00000073,              # add x6,x5,x5; ecall
    ]
    if elf[0x5000:] != b''.join(struct.pack('<I', w) for w in words):
        sys.exit('unexpected scalar RV64 expansion or relocation')


def main(compiler):
    original = (ROOT/'bootstrap/registers-seed.form').read_bytes()
    source = (ROOT/'bootstrap/registers.form').read_bytes()
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as work:
        root = Path(work).resolve()
        assembler = native.kernel('registers-seed', compiler, root)
        seed = assembler.read_bytes()
        for generation in (2, 3):
            assembly = native.assemble(source, assembler)
            if assembly != original:
                sys.exit(f'assembler generation {generation} changed the Sys source')
            executable, _ = native.compile_bytes(assembly, compiler, 'elf')
            if executable != seed:
                sys.exit(f'assembler generation {generation} changed the ELF')
            assembler = root/f'registers{generation}.elf'
            assembler.write_bytes(executable)
        check_translation(compiler, assembler)
    print(f'Form register assembler: three identical generations ({len(seed)} ELF bytes)')


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT/'bootstrap/native.elf')
