"""Admit a candidate COM1 RX image against the Form reference (no Lean).

./form --check FormLang/KSerialRx.form proves kr_generated (compiled rx),
kr_image (krImage evaluates to the pinned bytes krRxBytes), kr_emitted (114
bytes) and kr_decoded, with no axioms. The candidate is then compared byte
for byte with the evaluated krRxBytes. OPEN in Form: ports, checked, bounded
(see the FormLang/KSerialRx.form header).

usage: python3 -B scripts/krx/image.py CANDIDATE.bin
       python3 -B scripts/krx/image.py --selftest   (data mutant)
"""
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts' / 'kadmission'))
from reference import byte_list, parse  # noqa: E402

SOURCE = ROOT / 'FormLang' / 'KSerialRx.form'
AUDITED = ('kr_generated', 'kr_image', 'kr_emitted', 'kr_decoded')


def check(src: Path) -> subprocess.CompletedProcess:
    return subprocess.run([str(ROOT / 'form'), '--check', str(src)], capture_output=True, text=True)


def selftest() -> None:
    """Mask 0x9f -> 0x00 in the target block must break kr_image."""
    with tempfile.TemporaryDirectory(dir=__import__('os').environ.get('JCODE_SCRATCH_DIR')) as t:
        for f in (ROOT / 'FormLang').glob('*.form'):
            try:
                (Path(t) / f.name).write_bytes(f.read_bytes())
            except FileNotFoundError:
                pass
        mut = Path(t) / 'KSerialRx.form'
        old = 'def krMaskB : Bytes := bscons krb25 (bscons krb9f '
        text = mut.read_text()
        if text.count(old) != 1:
            sys.exit('mutant site missing')
        mut.write_text(text.replace(old, 'def krMaskB : Bytes := bscons krb25 (bscons krb00 '))
        bad = check(mut)
        if bad.returncode == 0 or 'declaration kr_image failed type checking' not in bad.stdout + bad.stderr:
            sys.exit('KSerialRx data mutant was not rejected at kr_image')
    print('KSerialRx: data mutant (AND mask 0x9f -> 0) rejected at kr_image')


def main() -> None:
    if sys.argv[1:] == ['--selftest']:
        return selftest()
    if len(sys.argv) != 2:
        sys.exit('expected Form RX image path')
    res = check(SOURCE)
    if res.returncode != 0:
        sys.exit(res.stdout + res.stderr)
    seen = set()
    for line in res.stdout.splitlines():
        m = re.match(r'checked (\S+) by term(?: axioms: (.*))?$', line)
        if m and m.group(1) in AUDITED:
            if m.group(2):
                sys.exit(f'{m.group(1)} depends on axioms: {m.group(2)}')
            seen.add(m.group(1))
    if seen != set(AUDITED):
        sys.exit(f'missing checked declarations: {sorted(set(AUDITED) - seen)}')
    ev = subprocess.run([str(ROOT / 'form'), '--eval', str(SOURCE), 'krRxBytes'], capture_output=True, text=True)
    if ev.returncode != 0 or not ev.stdout.startswith('('):
        sys.exit(ev.stdout + ev.stderr)
    expected = byte_list(parse(ev.stdout))
    actual = Path(sys.argv[1]).read_bytes()
    if actual != expected:
        sys.exit('Form RX image differs from KSerialRx kr_image')
    print(f'RX: all {len(actual)} Form bytes match KSerialRx kr_image')


if __name__ == '__main__':
    main()
