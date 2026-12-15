#!/usr/bin/env python3
"""Optional integration test. The system under test has no scripts or PATH tools."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[1]
PROFILE = 'demo-copy/toy-v6/exact-scope'


def check(kit):
    def run(*args, ok=True, host='./form'):
        result = subprocess.run([host, *args], cwd=kit, env={'PATH': ''},
                                capture_output=True, text=True, timeout=240)
        if result.returncode != (0 if ok else 1):
            raise AssertionError((args, result.returncode, result.stdout[-500:], result.stderr))
        return result.stdout

    shutil.copy2(ROOT/'form', kit/'form')
    shutil.copytree(ROOT/'bootstrap', kit/'bootstrap')
    for folder, pattern in [('FormLang', '*.form'), ('examples', 'double.form'),
                            ('config', 'runtime-policies.json')]:
        (kit/folder).mkdir()
        for path in (ROOT/folder).glob(pattern):
            shutil.copy2(path, kit/folder/path.name)
    run('--bootstrap', 'out')
    run('--bootstrap', 'out', ok=False)
    for names in [('form', 'out/form2', 'out/form3'),
                  ('bootstrap/native.elf', 'out/native2.elf', 'out/native3.elf'),
                  ('bootstrap/seed.elf', 'out/pipeline.elf'),
                  ('out/compiler2.bin', 'out/compiler3.bin'), ('out/stage2.bin', 'out/stage3.bin')]:
        data = [(kit/name).read_bytes() for name in names]
        if not data[0] or len(set(data)) != 1:
            raise AssertionError(names)
    for pin, name in [('compiler', 'compiler3.bin'), ('stage2', 'stage3.bin')]:
        if (kit/f'bootstrap/{pin}.sha256').read_text().strip() != sha256((kit/'out'/name).read_bytes()).hexdigest():
            raise AssertionError(name)
    run('--kind', 'serialized', 'bootstrap/stage1.form', 'out/replay', '--reference', 'out/stage1.ser')
    run('examples/double.form', 'out/double.elf', host='./out/form3')
    run('--check', 'FormLang/SelfHostExact.form')
    run('--check', 'FormLang/SysValidation.form')
    roots = sorted(str(p.relative_to(kit)) for p in (kit/'FormLang').glob('*.form'))
    # Force multiple directory reads and verify the exact sorted inventory.
    for i in range(1200):
        (kit/'FormLang'/f'other{i}').touch()
    if run('--audit').splitlines() != [*(f'checking {r}' for r in roots), 'Form proof audit passed']:
        raise AssertionError('incorrect proof inventory')
    missing = kit/'FormLang/SelfHost.form'
    saved = missing.read_bytes()
    missing.unlink()
    run('--audit', ok=False)
    missing.write_bytes(saved)
    extra = kit/'FormLang/A.form'
    extra.symlink_to('Equality.form')
    run('--audit', ok=False)
    extra.unlink()
    extra.write_text('theorem broken : forall (P : Prop), P by term Prop')
    run('--audit', ok=False)
    extra.unlink()

    # Exercise the large aggregate frame through the last action, not only
    # long comments. One over-budget root and a late type error must fail.
    for i in range(4):
        text = 'def P : Type := Prop\n' if not i else f'import F{i-1}\n'
        text += ''.join(f'def T{i}_{j} : Type := ' + 'P->'*80 + 'P\n' for j in range(300))
        (kit/f'F{i}.form').write_text(text.ljust(131072))
    if len(run('--check', 'F3.form').splitlines()) != 1201:
        raise AssertionError('truncated term batch')
    (kit/'F4.form').write_text('import F3\n')
    run('--check', 'F4.form', ok=False)
    last = kit/'F3.form'
    last.write_text(last.read_text().replace('T3_299 : Type', 'T3_299 : Prop'))
    run('--check', 'F3.form', ok=False)
    (kit/'input').write_bytes(b'\x01\x00')
    args = ('--check-release', 'input', '--profile', PROFILE, '--evidence', 'out/proof.zip')
    run(*args)
    archive = kit/'out/proof.zip'
    prior = archive.read_bytes()
    with ZipFile(archive) as z:
        manifest = json.loads(z.read('manifest.json'))
        if (manifest['format'] != 'formlang-check-evidence-v1' or z.read('artifact.bin') != b'\x01\x00'
                or manifest['checker_sha256'] != sha256((kit/'form').read_bytes()).hexdigest()):
            raise AssertionError('incorrect evidence bundle')
    (kit/'input').write_bytes(b'\x02\x00')
    run(*args, ok=False)
    if archive.read_bytes() != prior:
        raise AssertionError('failed admission replaced prior output')
    (kit/'bootstrap/form.sha256').write_bytes(b'0'*64 + b'  form\n')
    run('--bootstrap', 'bad', ok=False)
    if (kit/'bad').exists():
        raise AssertionError('published after a failed pin')
    print(f'PASS: empty PATH, no scripts or Lean sources, three identical hosts, '
          f'RV64 and ISA fixed points, {len(roots)} proof roots and replay evidence')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        check(Path(tmp).resolve())
