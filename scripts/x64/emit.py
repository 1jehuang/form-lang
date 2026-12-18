"""Build private inputs to x64obj. Only x64obj publishes the checked outputs."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from form_objects import ROOT, checked_fixture

USER = 'form_copy_from_user'


def run(*args):
    result = subprocess.run(args, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f'{args[0]} failed: {result.stdout}')
    return result.stdout.strip()


def read_fixup(obj, data):
    """Accept one read entry with two section-relative PC32s, or no entry at all."""
    report = run('readelf', '-Wr', obj)
    if not data and report == 'There are no relocations in this file.':
        return ''
    # Two zero placeholders followed by write=0. Reject all other content,
    # including other relocation sections (in particular, code relocations).
    lines = report.splitlines()
    if data != bytes(12) or len(lines) != 4 or not lines[0].startswith("Relocation section '.rela.data' "):
        raise ValueError(f'{obj}: unexpected exception table or relocations: {report}')
    targets = []
    for field, line in zip((0, 4), lines[2:]):
        offset, _, kind, value, symbol, sign, addend = line.split()
        if (int(offset, 16), kind, int(value, 16), symbol, sign) != (field, 'R_X86_64_PC32', 0, '.text', '+'):
            raise ValueError(f'{obj}: unexpected relocation: {line}')
        targets.append(str(int(addend, 16)))
    return ' '.join(targets)


def assemble_user(directory, name, source):
    assembly = directory / f'{name}.s'
    obj = directory / f'{name}.gas.o'
    run('./form', '--assembly', source, assembly)
    run('as', '--64', '--fatal-warnings', '-o', obj, assembly)
    if run('nm', '-g', obj).split() != ['0000000000000000', 'T', USER]:
        raise ValueError(f'{obj}: expected only {USER} at .text+0')
    for section in ('.text', '.data'):
        run('objcopy', '-O', 'binary', '-j', section, obj, directory / (name + section))
    fixup = read_fixup(obj, (directory / f'{name}.data').read_bytes())
    (directory / f'{name}.fixup').write_text(fixup, encoding='ascii')


def build(directory, symbols):
    for symbol in symbols:
        checked_fixture(directory, symbol, HERE / f'{symbol}.form')

    # The pinned compiler's --object wraps a Sys body and emits no fixups.
    # Assemble the bare leaf instead. Mutate the *source*, never the ELF.
    run('sha256sum', '--check', '--status', 'bootstrap/form.sha256')
    source = HERE / f'{USER}.form'
    assemble_user(directory, USER, source)
    text = source.read_text(encoding='ascii')
    table = 'machine .data\n'
    landing = 'machine .long userDone - .\n'
    if text.count(table) != 1 or text.count(landing) != 1:
        raise ValueError('expected a unique user-copy table and recovery label')
    for suffix, mutant in [('notable', text.partition(table)[0] + table),
                           ('land', text.replace(landing, 'machine .long userReturn - .\n'))]:
        name = f'{USER}_mut_{suffix}'
        path = directory / f'{name}.form'
        path.write_text(mutant, encoding='ascii')
        assemble_user(directory, name, path)


if __name__ == '__main__':
    os.environ['LC_ALL'] = 'C'
    build(Path(sys.argv[1]).absolute(), sys.argv[2:])
