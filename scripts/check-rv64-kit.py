#!/usr/bin/env python3
"""Reproduce the native compiler twice using only the development transport kit.

This checks dependencies, not confinement. No Lean sources, build caches,
or legacy host prefix parser are included.
"""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ('reference-bootstrap.sh', 'check-form-bootstrap.py',
           'native-build.py', 'native_artifact.py', 'rv64_guest.py', 'compile-image.sh',
           'native-replay.py')
INPUTS = ('registers-seed.form', 'registers.form', 'simd.form', 'logic.form', 'logic_source.form',
          'imports.form', 'module.form', 'affine.form', 'affine_source.form',
          'parse.form', 'term.form', 'replay.form', 'native.form', 'native.elf',
          'native.sha256', 'seed.elf', 'pipeline.form', 'stage1.form', 'compiler.sha256',
          'stage2.sha256', 'replay.sha256')


def main():
    qemu = (os.getenv('QEMU') or shutil.which('qemu-system-riscv64') or
            str(Path.home()/'.local/qemu-rv/usr/bin/qemu-system-riscv64'))
    with tempfile.TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as tmp:
        kit = Path(tmp).resolve()
        for folder, names in [('bootstrap', INPUTS), ('scripts', SCRIPTS),
                              ('examples', ('double.form', 'image.form', 'simd.form')),
                              ('FormLang', ('Ledger.form', 'BoundLedger.form', 'Equality.form',
                                            'Core.form', 'Refine.form', 'Claims.form'))]:
            (kit/folder).mkdir()
            for name in names:
                shutil.copy2(ROOT/folder/name, kit/folder/name)
        tools = kit/'bin'
        tools.mkdir()
        for name in ['bash', 'cat', 'cmp', 'dirname', 'mkdir', 'mktemp', 'mv', 'rm', 'sha256sum', 'python3']:
            tool = shutil.which(name)
            if not tool:
                sys.exit(f'missing bootstrap tool: {name}')
            (tools/name).symlink_to(Path(tool).absolute())
        env = dict(PATH=str(tools), HOME=str(kit), LC_ALL='C', PYTHONNOUSERSITE='1',
                   QEMU=str(Path(shutil.which(qemu) or qemu).absolute()), JCODE_SCRATCH_DIR=str(kit))
        subprocess.run(['bash', 'scripts/reference-bootstrap.sh', 'out'], cwd=kit, env=env,
                       check=True, timeout=480)
        for args in (['examples/double.form', 'out/double.elf'],
                     ['--unverified', 'examples/simd.form', 'out/simd.elf'],
                     ['--check', 'examples/image.form'],
                     ['--check', 'FormLang/Ledger.form'],
                     ['--check', 'FormLang/BoundLedger.form'],
                     ['--check', 'FormLang/Claims.form'],
                     ['--check', 'FormLang/Refine.form']):
            subprocess.run(['python3', 'scripts/native-build.py', '--rv64-seed', 'out/native3.elf', *args], cwd=kit, env=env,
                           check=True, timeout=60)
        # Exercise the image marker without the independent affine proof.
        sample = kit/'examples/image.form'
        exact = sample.read_text().split('theorem sum')[0]
        sample.write_text(exact)
        cmd = ['python3', 'scripts/native-build.py', '--rv64-seed', 'out/native3.elf']
        dest = kit/'out/probe.elf'
        subprocess.run([*cmd, sample, dest], cwd=kit, env=env, check=True, timeout=60)
        prior = dest.read_bytes()
        missing = b'executable requires a linked proof or --unverified'
        for path, text, flags, error in [
                (sample, exact.replace('x + y', 'y + x'), ['--unverified'],
                 b'declaration exact_row failed type checking'),
                (sample, 'S L 0 1\nL 1 2\ntheorem scratch : out0 = 1 by affine\n', [], missing),
                (sample.with_suffix('.txt'), 'L 0 1', [], missing)]:
            path.write_text(text)
            failed = subprocess.run([*cmd, path, dest, *flags], cwd=kit, env=env,
                                    capture_output=True, timeout=60)
            if failed.returncode != 1 or failed.stderr.strip() != error or dest.read_bytes() != prior:
                raise AssertionError(f'RV64 admission control: {failed!r}')
        source = (kit/'bootstrap/native.elf').read_bytes()
        if not source.startswith(b'\x7fELF'):
            sys.exit('not an ELF seed')
        for generation in (2, 3):
            if (kit/f'out/native{generation}.elf').read_bytes() != source:
                sys.exit(f'ELF generation {generation} differs from the seed')
        print(f'PASS: Lean-free kit, seed == native2 == native3, {len(source)} bytes, '
              f'SHA256 {hashlib.sha256(source).hexdigest()}')


if __name__ == '__main__':
    main()
