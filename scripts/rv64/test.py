"""After `lake build rv64boot`, run `python3 scripts/rv64/test.py` for negative controls."""
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(work):
    # Mutate only private copies. Imported Form siblings must be regular files.
    sources = work / 'scripts/rv64'
    modules = work / 'FormLang'
    shutil.copytree(HERE, sources)
    shutil.copyfile(HERE.parent / 'form_objects.py', sources.parent / 'form_objects.py')
    modules.mkdir()
    for path in (ROOT / 'FormLang').glob('*.form'):
        shutil.copyfile(path, modules / path.name)
    for path in ('bootstrap', 'form'):
        (work / path).symlink_to(ROOT / path)

    out = work / 'out'
    cmd = [ROOT / '.lake/build/bin/rv64boot', out]
    subprocess.run(cmd, cwd=work, check=True, timeout=30)
    previous = {p.name: b'prior' for p in out.iterdir()}
    for name, data in previous.items():
        (out / name).write_bytes(data)

    def reject(path, mutant, diagnostic):
        original = path.read_bytes()
        path.write_text(mutant, encoding='ascii')
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True, timeout=30)
        path.write_bytes(original)
        if not result.returncode or diagnostic not in result.stderr:
            raise AssertionError(f'{path.name}: expected {diagnostic}, got {result.stderr}')
        if {p.name: p.read_bytes() for p in out.iterdir()} != previous:
            raise AssertionError(f'{path.name}: failed build published output')

    # An unused limit, a zero register and the rejected third send can all
    # change without changing the UART or retirement count.
    for file, before, after in [('empty.form', 'A 0', 'F'),
                                ('kernel.form.in', '65,1500', '65,1499'),
                                ('store-zero.form', 'T 27 0', 'T 27 1'),
                                ('form-kernel.form.in', 'L 2 99', 'L 2 98')]:
        path = sources / file
        reason = ('differs from bootstrap reference' if file == 'empty.form'
                  else 'fixture_image failed type checking')
        reject(path, path.read_text().replace(before, after), reason)
    for file, before, after in [('KernelReady.form', 'L 16 60', 'L 16 61'),
                                ('KernelCarve.form', 'R 16 1', 'R 16 2')]:
        path = modules / file
        reject(path, path.read_text().replace(before, after), 'failed type checking')

    # Corrupt an unused field, a page table or the payload after --reference.
    # Lean must still reject the actual files, not rely on a zero exit status.
    builder = sources / 'build.py'
    for file, offset, reason in [('store-zero.bin', 31, 'Form ISA mismatch'),
                                 ('kernel.elf', 0x2000, 'boot ELF mismatch'),
                                 ('form-kernel.elf', 0x5000, 'boot ELF mismatch')]:
        reject(builder, builder.read_text() + f'''
path = Path(sys.argv[1]) / {file!r}
data = bytearray(path.read_bytes())
data[{offset}] ^= 1
path.write_bytes(data)
''', f'{Path(file).stem}: {reason}')
    print('rv64boot: source, proof, ISA and ELF mutants rejected before publication')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
