"""Build private inputs to x64obj. Only x64obj publishes the checked outputs."""
import os
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from form_objects import ROOT, checked_fixture

USER = 'form_copy_from_user'
# Do not derive a pin from the candidate. The two deliberately broken
# fixup tables have their own profile, never accepted for the real leaf.
USER_PIN = '2:8c47ef88abf1effffc825ebe2f542183bfc8cce7d65540ba064a0064230b665a form_copy_from_user'
CONTROL_PIN = ('2:9b0e2ce5bdb5a413d976bb8d95a554d20344a618503d5b8acf95007af0e48777 '
               'form_copy_from_user_mut_notable form_copy_from_user_mut_land')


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


def assemble_user(directory, source, entry):
    name = source.stem
    pin = USER_PIN if name == USER else CONTROL_PIN
    assembly = directory / f'{name}.s'
    obj = directory / f'{name}.gas.o'
    options = ['--assembly', '--architecture']
    if name in (f'{USER}_mut_notable', f'{USER}_mut_land'):
        refused = directory / f'{name}.rejected.s'
        result = subprocess.run(['./form', *options, pin, source, refused], cwd=ROOT,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if (result.returncode != 1 or refused.exists() or
                'invalid, cyclic or excessive architecture flow' not in result.stdout):
            raise RuntimeError(f'{name}: expected fixup admission rejection: {result}')
        # Forge only the broken tables for x64obj's independent negative controls.
        options.insert(0, '--unverified')
        pin = pin.removeprefix('2:')
    run('./form', *options, pin, source, assembly)
    run('as', '--64', '--fatal-warnings', '-o', obj, assembly)
    if run('nm', '-g', obj).split() != ['0000000000000000', 'T', USER]:
        raise ValueError(f'{obj}: expected only {USER} at .text+0')
    if f'0000000000000000 t fk_3_{entry}' not in run('nm', obj).splitlines():
        raise ValueError(f'{obj}: raw entry does not coincide with {USER}')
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
    assemble_user(directory, source, 'copyUser')
    text = source.read_text(encoding='ascii')
    table = 'machine .data\n'
    landing = 'machine .long userDone - '
    if text.count(table) != 1 or text.count(landing) != 1:
        raise ValueError('expected a unique user-copy table and recovery label')
    for dependency in ('UserCopyAbi.form', 'UserCopyControls.form'):
        shutil.copyfile(HERE / dependency, directory / dependency)
    for suffix, entry, mutant in [
        ('notable', 'noTable', text.partition(table)[0] + table),
        ('land', 'badLanding', text.replace(landing, 'machine .long userReturn - ')),
    ]:
        name = f'{USER}_mut_{suffix}'
        path = directory / f'{name}.form'
        mutant = mutant.replace('UserCopyModel', 'UserCopyControls')
        mutant = mutant.replace('fk_3_copyUser:', f'fk_3_{entry}:')
        path.write_text(mutant, encoding='ascii')
        assemble_user(directory, path, entry)


if __name__ == '__main__':
    os.environ['LC_ALL'] = 'C'
    build(Path(sys.argv[1]).absolute(), sys.argv[2:])
