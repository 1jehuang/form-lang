#!/usr/bin/env python3
"""Bind a concrete linked symbol to the corresponding proved FormLang declaration."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile
import sys
sys.dont_write_bytecode = True
from check_bytes import ROOT, extract

# No user-supplied Lean expressions. Each entry names the checked body and any
# extra proof connecting its operational interpretation to the emitted bytes.
TARGETS = {
    'form_strict_sum': ('StrictX86Sum', ['checked', 'checkedOptimal', 'slower_not_optimal']),
    'form_sum_pair': ('X86PairSum', ['checked', 'linked', 'loads_optimal']),
    'form_copy': ('X86CopyFn', ['checked', 'linked']),
    'form_sum': ('X86SliceSumFn', ['strict', 'optimal']),
}
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}

def check(path, symbol):
    mod, audits = TARGETS[symbol]
    code = extract(path.read_bytes(), symbol, expected_size=None)
    if len(code) > 4096:
        raise ValueError('unexpectedly large pilot leaf')
    ns = 'FormLang.' + mod
    module = 'FormLang.Experiments.' + mod
    subprocess.run(['lake', 'build', module], cwd=ROOT, check=True)
    src = f'import {module}\nopen {ns}\n'
    release = "strict" if symbol == "form_sum" else "checked"
    iface = 'machine' if symbol == 'form_strict_sum' else 'iface'
    src += f"def released : FormLang.Fn {ns}.{iface} .full := {ns}.{release}\n"
    if symbol == 'form_strict_sum':
        src += 'def checkedOptimal := FormLang.Fn.optimal checked\n'
        src += 'example : checked.body = .op leaf := rfl\n'
    src += 'theorem linkedBytes : (' + repr(list(code)) + ' : List UInt8) = certifiedBytes := by decide\n'
    for decl in ['linkedBytes'] + audits:
        src += '#print axioms ' + (decl if decl in ('linkedBytes','checkedOptimal') else ns+'.'+decl) + '\n'
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'Certificate.lean'; file.write_text(src)
        run = subprocess.run(['lake','env','lean',str(file)], cwd=ROOT, text=True, capture_output=True)
    log = run.stdout + run.stderr
    if run.returncode:
        raise ValueError(f'Lean rejected {symbol}:\n{log}')
    reports = re.findall(r'depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms', log)
    if len(reports) != 1 + len(audits):
        raise ValueError(f'missing axiom audit: {log}')
    extra = {x.strip() for report in reports for x in report.split(',') if x.strip()} - STANDARD
    if extra:
        raise ValueError(f'undeclared axioms: {sorted(extra)}')
    grade = 'full optimality in declared model'
    print(f'checked {symbol}: {code.hex(" ")} ({len(code)} bytes), {grade}')

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf', type=Path); p.add_argument('symbol', choices=TARGETS)
    args = p.parse_args()
    try: check(args.elf, args.symbol)
    except (ValueError, OSError, subprocess.CalledProcessError) as e: p.exit(1, f'contract check failed: {e}\n')
