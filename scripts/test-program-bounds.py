#!/usr/bin/env python3
"""Check bounded whole-image admission and preservation on rejection."""
import argparse
import os
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory

helpers = runpy.run_path(str(Path(__file__).with_name('test-program.py')))
copy_deps, replace = helpers['copy_deps'], helpers['replace']


def test(work, compiler, name):
    copy_deps(work, name)
    source = work / (name + '.form')
    original = source.read_text()
    output = work / 'artifact'

    def exercise(text, reject=None):
        source.write_text(text)
        modes = [['--kind', 'form', source, output], ['--check', source]]
        if name == 'BoundBranch':
            modes.append(['--cost', source])
        for args in modes:
            before = output.read_bytes() if output.exists() else None
            p = subprocess.run([compiler, *args], cwd=work, capture_output=True, text=True, timeout=60)
            log = p.stdout + p.stderr
            if reject:
                assert p.returncode == 1 and reject in log, (args, reject, log[-500:])
                assert output.read_bytes() == before, args
                continue
            assert p.returncode == 0, (args, log[-500:])
            if args[0] == '--cost':
                for visits in (1, 2):
                    assert f'instructions={visits} loads=0 stores=0 branches=1 flushes=0' in log, log[-500:]
            else:
                assert 'checked boundCorrect by term' in log and output.stat().st_size, args

    exercise(original)
    if name == 'BoundMemory':
        exercise(replace(original, '3 2 1 0', '3 2 0 0'), 'declaration boundCorrect')
        cap = 'four one one one one'
        for i in range(5):
            smaller = cap.split()
            smaller[i] = 'three' if i == 0 else 'zero'
            exercise(replace(original, cap, ' '.join(smaller)), 'declaration boundPrices')
        model = work / 'ProgramBound.form'
        # Preserve definitional equality but change the recognized body.
        model.write_text(replace(model.read_text(), '(spec s)', '(spec (pick ProgState yes s s))'))
        exercise(original, 'missing implementation proof')
        return
    exercise(replace(original, 'prSet s one', 'prSet s two'), 'declaration boundCorrect')
    for cap in ('one zero zero one zero', 'two zero zero zero zero'):
        exercise(replace(original, 'mk two zero zero one zero', 'mk ' + cap), 'declaration boundPrices')
    # Append work after the old exit. The path proofs still reach PC 2, not 3.
    exercise(replace(original, 'A 2', 'A 3').replace('1 1 0 1\n', '1 1 0 1\n1 1 0 1\n'),
             'declaration boundCorrect')
    # Change the scalar/vector cutoff without affecting either example opcode.
    model = work / 'Program.form'
    model.write_text(replace(model.read_text(), 'four) (prScalar', 'three) (prScalar'))
    exercise(original, 'missing implementation proof')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', nargs='?', type=Path, default=helpers['ROOT'] / 'form')
    compiler = parser.parse_args().compiler.resolve(strict=True)
    for name in ('BoundMemory', 'BoundBranch'):
        with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
            test(Path(directory), compiler, name)
    print('Form: bounded branch, incorrect results, ceilings, extra work and stale semantics passed')
