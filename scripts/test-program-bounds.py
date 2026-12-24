#!/usr/bin/env python3
"""Check bounded whole-image admission and preservation on rejection."""
import argparse
import os
from pathlib import Path
import runpy
import struct
import subprocess
from tempfile import TemporaryDirectory

helpers = runpy.run_path(str(Path(__file__).with_name('test-program.py')))
copy_deps, replace = helpers['copy_deps'], helpers['replace']
WRONG = 'declaration boundCorrect failed type checking'


def test(work, compiler, name):
    copy_deps(work, name)
    source = work / (name + '.form')
    original = source.read_text()
    output = work / 'artifact'
    if name == 'BoundVector':
        # Named source lowers to setup, constant, four-lane read, broadcast.
        image = struct.pack('<16Q', 16, 2, 0, 0, 0, 0, 2, 0, 20, 0, 0, 0, 19, 1, 0, 0)
    else:
        # Proof replay must not change the raw ISA rows.
        rows = original.split('\nA ', 1)[1].split('\n\n', 1)[0].splitlines()
        assert int(rows[0]) == len(rows) - 1
        image = b''.join(struct.pack('<4Q', *map(int, row.split())) for row in rows[1:])

    def exercise(text, reject=None, check_reject=None):
        source.write_text(text)
        modes = [['--kind', 'form', source, output], ['--check', source]]
        if name in ('BoundBranch', 'BoundVector'):
            modes.append(['--cost', source])
        for args in modes:
            before = output.read_bytes() if output.exists() else None
            p = subprocess.run([compiler, *args], cwd=work, capture_output=True, text=True, timeout=60)
            log = p.stdout + p.stderr
            expected = check_reject if args[0] == '--check' and check_reject else reject
            if expected:
                assert p.returncode == 1 and expected in log, (args, expected, log[-500:])
                assert output.read_bytes() == before, args
                continue
            assert p.returncode == 0, (args, log[-500:])
            if args[0] == '--cost' and name == 'BoundVector':
                # Five visits are allowed, only four are billed.
                assert 'rows=4 scalar_registers=1 vector_groups=2' in log.splitlines(), log[-500:]
                assert ('  instructions=4 loads=4 stores=0 branches=0 flushes=0 '
                        'read_bytes=32 write_bytes=0') in log.splitlines(), log[-500:]
            elif args[0] == '--cost':
                for visits in (1, 2):
                    assert f'instructions={visits} loads=0 stores=0 branches=1 flushes=0' in log, log[-500:]
            else:
                assert 'checked boundCorrect by term' in log.splitlines(), args
            assert output.read_bytes() == image, args

    exercise(original)
    if name == 'BoundVector':
        exercise(replace(original, 'mk five four', 'mk four four'))
        exercise(replace(original, 'mk five four', 'mk three four'), WRONG)
        exercise(replace(original, 'mk five four', 'mk five three'), WRONG)
        exercise(replace(original, 'p = 2', 'p = 3'), WRONG)
        return
    if name == 'BoundLoop':
        # Five visits to four rows. Extra fuel is allowed but cannot turn a
        # nonterminating path or a misaligned half-word read into success.
        exercise(replace(original, 'mk five', 'mk six'))
        exercise(replace(original, 'mk five', 'mk four'), WRONG)
        exercise(replace(original, 'zero three zero', 'zero two zero'), WRONG)
        exercise(replace(original, '0 0 0 0', '0 0 1 0'), WRONG)
        # The compact backend reaches the proof. The default lowering
        # rejects this subword instruction before the proof is checked.
        exercise(replace(original, '0 0 0 0', '8 0 0 1'), WRONG,
                 check_reject='native compiler rejected program')
        # A bad interpreter must fail the soundness proof itself.
        model = work / 'ProgramResult.form'
        model.write_text(replace(model.read_text(), '(beq pc (prLen p)) (prGo pc s c0) prStuck',
                                 'yes (prGo pc s c0) prStuck'))
        exercise(original, 'declaration puReplay failed type checking')
        return
    if name == 'BoundMemory':
        exercise(replace(original, '3 2 1 0', '3 2 0 0'), WRONG)
        cap = 'four one one one one'
        for i in range(5):
            smaller = cap.split()
            smaller[i] = 'three' if i == 0 else 'zero'
            exercise(replace(original, cap, ' '.join(smaller)), WRONG)
        model = work / 'ProgramBound.form'
        # Preserve definitional equality but change the recognized body.
        model.write_text(replace(model.read_text(), '(spec s)', '(spec (pick ProgState yes s s))'))
        exercise(original, 'missing implementation proof')
        return
    exercise(replace(original, 'prSet s one', 'prSet s two'), WRONG)
    for cap in ('one zero zero one zero', 'two zero zero zero zero'):
        exercise(replace(original, 'mk two zero zero one zero', 'mk ' + cap), WRONG)
    # Append work after the old exit. The original skip no longer exits.
    exercise(replace(original, 'A 2', 'A 3').replace('1 1 0 1\n', '1 1 0 1\n1 1 0 1\n'), WRONG)
    # Change the scalar/vector cutoff without affecting either example opcode.
    model = work / 'Program.form'
    model.write_text(replace(model.read_text(), 'four) (prScalar', 'three) (prScalar'))
    exercise(original, 'missing implementation proof')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('compiler', nargs='?', type=Path, default=helpers['ROOT'] / 'form')
    compiler = parser.parse_args().compiler.resolve(strict=True)
    for name in ('BoundLoop', 'BoundMemory', 'BoundBranch', 'BoundVector'):
        with TemporaryDirectory(dir=os.getenv('JCODE_SCRATCH_DIR')) as directory:
            test(Path(directory), compiler, name)
    print('Form: bounded branch, memory, loop and vector, all five limits, faults and stale semantics passed')
