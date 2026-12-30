#!/usr/bin/env python3
"""Replay the linked print controls. Only a checked Form theorem counts, never a timeout."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SITES = HERE / 'sites.txt'
# No edit here touches a literal, its definition snippet or its use snippet.
# Require the independent snippet checks to succeed on each changed image.
EDITS = [
    ('wrong prologue', 0xe2d, 0x20, 0x10),
    ('uninitialized first load', 0xe35, 0xf8, 0xf0),
    ('outside frame', 0xe31, 0xf8, 0xd8),
    ('partial slot overlap', 0xe31, 0xf8, 0xf7),
    ('unknown opcode', 0xe83, 0x48, 0x90),
    ('intervening call target', 0xe8b, 0x21, 0x22),
    ('near branch into displacement', 0xf09, 0x3c, 0x3d),
    ('branch bypasses reload', 0xf09, 0x3c, 0x40),
    ('possible alias through cursor', 0x110a, 0x78, 0xa8),
    ('intervening local overwrite', 0x112c, 0xd8, 0xf0),
    ('short branch bypasses definition', 0x152c, 0x2c, 0x0b),
    ('old signal dispatch target', 0x17c5, 0x8e, 0xad),
    ('old fault dispatch target', 0x1aed, 0x4d, 0x6c),
    ('back edge into instruction', 0x17dc, 0x9a, 0x9b),
    ('near back edge into instruction', 0x1867, 0x0c, 0x0d),
    ('uninitialized reload after taskSchedule', 0x17e9, 0xf8, 0xf0),
    ('broken return', 0x1b66, 0xc3, 0xca),
]


def inventory(image):
    result = subprocess.run([sys.executable, '-B', HERE.parent / 'kernel/linked.py',
                             '--print-sites', '--', image], check=True, stdout=subprocess.PIPE)
    if result.stdout != SITES.read_bytes():
        raise ValueError('reviewed inventory differs from the actual source-to-link result')
    rows = [list(map(int, line.split())) for line in result.stdout.splitlines()]
    if len(rows) != 10 or len({r[0] for r in rows}) != 10 or len({r[1] for r in rows}) != 6:
        raise ValueError('incomplete origin or call set')
    return rows


def quote(work, data):
    raw = subprocess.run(['od', '-An', '-v', '-tu1'], input=data, check=True, stdout=subprocess.PIPE)
    text = subprocess.run(['awk', '-f', HERE / 'quote.awk', SITES, '-'], input=raw.stdout,
                          check=True, stdout=subprocess.PIPE).stdout
    (work / 'KPrintInput.form').write_bytes(text)


def prove(work, form, label, source):
    (work / 'Control.form').write_text(source)
    out = subprocess.run([form, '--check', 'Control.form'], cwd=work, env={'PATH': ''},
                         capture_output=True, text=True, timeout=240)
    names = re.findall(r'^theorem (\w+)', source, re.M)
    receipts = out.stdout.splitlines()
    if (out.returncode or out.stderr or not names or
            not all(receipts.count(f'checked {n} by term') == 1 for n in names)):
        raise RuntimeError(f'{label}: missing proof or failed check\n{out.stdout[-300:]}{out.stderr}')
    print('PASS:', label, flush=True)


def absent(pc, rows):
    # The index is only a hint. kj_missing requires membership of the selected
    # body in the actual caller list and failure of its real state table.
    i = sum(pc >= edge for edge in (3775, 5235, 5535, 5660))
    return f'''theorem missing{pc} : Holds (notB (kjPresent (krTableN kSlices kSz kjT{i} {rows}))) := decide
theorem refused{pc} : Holds (notB (krCheckN kSlices kSz {rows})) :=
  kj_missing kSlices kSz {rows} kjT{i} kj_mem{i} missing{pc}
'''


def omissions(rows):
    code = 'import KPrintImage\nimport KPrintRefusal\n'
    for pc, *_ in rows:
        rest = '(nilL KrRowN)'
        for d, *_ in reversed(rows):
            if pc != d:
                rest = f'(consL KrRowN kSite{d} {rest})'
        code += f'def left{pc} : List KrRowN := {rest}\n' + absent(pc, f'left{pc}')
    return code


def run(work, image, form):
    rows = inventory(image)
    original = image.read_bytes()
    for path in (ROOT / 'FormLang').glob('*.form'):
        shutil.copyfile(path, work / path.name)
    shutil.copy(HERE / 'KPrintImage.form', work)
    quote(work, original)
    prove(work, form, 'all callee and site flips', (HERE / 'Controls.form').read_text())
    prove(work, form, 'valid but unreachable origin', (HERE / 'Dead.form').read_text())
    prove(work, form, 'ten single-origin omissions', omissions(rows))

    def change(pc, before, after):
        data = bytearray(original)
        if data[4096 + pc] != before or before == after:
            raise ValueError(f'wrong edit at {pc:#x}')
        data[4096 + pc] = after
        quote(work, data)

    for label, pc, before, after in EDITS:
        change(pc, before, after)
        prove(work, form, label, '''import KPrintImage
import KPrintRefusal
theorem unchangedSites : Holds (kjAdmission kSlices kSz kRows) := decide
''' + absent(pc, 'kRows'))
    # A change to an overwritten register may pass the checker. This is
    # deliberate: the control-flow proof is not a second image digest.
    change(0xe86, 10, 11)
    prove(work, form, 'irrelevant immediate', (HERE / 'Resident.form').read_text())
    for name, offset in [('redirected near call', 4096 + rows[0][1] + 5), ('callee', 0x1903)]:
        changed = bytearray(original)
        changed[offset] ^= 1
        quote(work, changed)
        prove(work, form, name, '''import KPrintImage
theorem siteRefused : Holds (notB (kjAdmission kSlices kSz kRows)) := decide
''')
    print('PASS: 95 callee bytes,', sum(len(r) - 3 + 21 for r in rows),
          'caller/literal controls, 6 uses, 10 origins,', len(EDITS), 'isolated edits')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('image', type=Path)
    parser.add_argument('--form', type=Path, default=ROOT / 'form')
    args = parser.parse_args()
    os.environ['LC_ALL'] = 'C'
    with tempfile.TemporaryDirectory(prefix='print-controls-') as tmp:
        run(Path(tmp), args.image.resolve(), args.form.resolve())
