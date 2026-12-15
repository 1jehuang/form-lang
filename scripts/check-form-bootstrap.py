"""Recreate the register frontend from itself, using the freshly rebuilt Sys compiler."""
import importlib
import os
from pathlib import Path
import sys
import tempfile

native = importlib.import_module('native-build')
ROOT = Path(__file__).resolve().parents[1]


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
    print(f'Form register assembler: three identical generations ({len(seed)} ELF bytes)')


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) == 2 else ROOT/'bootstrap/native.elf')
