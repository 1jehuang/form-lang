"""Reject every changed transition and check the published Python table independently."""
import ast
import os
from pathlib import Path
import subprocess
import sys
import tempfile


FIP = Path(__file__).resolve().parents[1] / 'fip'
FORM = FIP.parents[2] / 'form'
STATES = ('sbOpen', 'sbMatched', 'sbReady', 'sbDurable', 'sbDead')
EVIDENCE = ('sbMatch', 'sbSeal', 'sbDeliver', 'sbDrop')


def table(source):
    return subprocess.check_output(['awk', '-f', FIP / 'sandbox.awk', source], text=True)


def check(directory, installed):
    candidate = directory / 'SandboxGate.form'
    text = (FIP / candidate.name).read_text()
    candidate.write_text(text)
    receipt = subprocess.check_output([FORM, '--check', candidate], text=True)
    assert 'checked sbExact by term' in receipt.splitlines()
    row = table(candidate)
    assert row.startswith('GATE = ')
    matrix = ast.literal_eval(row.split(' = ')[1])
    assert matrix == tuple(tuple(i + 1 if i == j and i < 3 else 4 for j in range(5)) for i in range(4))
    if installed:
        assert [line for line in installed.read_text().splitlines(True) if line.startswith('GATE = ')] == [row]
    lines = [line for line in text.splitlines() if ':= sbRow ' in line]
    assert len(lines) == 4
    rejected = 0
    for line, theorem in zip(lines, EVIDENCE):
        for index in range(8, 13):
            for state in STATES:
                words = line.split()
                if words[index] == state:
                    continue
                words[index] = state
                candidate.write_text(text.replace(line, ' '.join(words)))
                changed = table(candidate)
                assert changed != row
                res = subprocess.run([FORM, '--check', candidate], text=True,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=10)
                assert res.returncode == 1 and f'declaration {theorem} failed type checking' in res.stdout, res.stdout[-512:]
                rejected += 1
    assert rejected == 80
    for other in ('', lines[1], lines[0].replace('sbMatched', 'other'), lines[0] + '\n' + lines[0]):
        candidate.write_text(text.replace(lines[0], other))
        assert subprocess.run(['awk', '-f', FIP / 'sandbox.awk', candidate], capture_output=True).returncode == 1
    print('PASS: exact checkpoint table, all 80 one-cell changes rejected in Form and 4 invalid quotations')


if __name__ == '__main__':
    if not __debug__ or len(sys.argv) not in (1, 2):
        raise SystemExit('usage: python3 -IBS test_sandbox_gate.py [FORM-SANDBOX]')
    with tempfile.TemporaryDirectory(dir=os.environ.get('JCODE_SCRATCH_DIR')) as work:
        check(Path(work), Path(sys.argv[1]) if len(sys.argv) == 2 else None)
