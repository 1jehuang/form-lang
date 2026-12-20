"""Admit a candidate COM1 TX image against the Form reference (no Lean).

./form --check FormLang/KSerialImage.form proves ks_image (ksImage evaluates to
the pinned bytes ksTxBytes), ks_emitted (88 bytes) and ks_decoded, FormLang/KSerial.form proves ks_ports,
ks_transmit and ks_checked, and both print each declaration's axioms. The
candidate is then compared byte for byte with the evaluated ksTxBytes.

usage: python3 -B scripts/kserial/image.py CANDIDATE.bin
"""
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'scripts' / 'kadmission'))
from reference import byte_list, parse  # noqa: E402

IMAGE = ROOT / 'FormLang' / 'KSerialImage.form'
PORTS = ROOT / 'FormLang' / 'KSerial.form'
AUDITED = ('ks_checked', 'ks_transmit', 'ks_ports', 'ks_decoded', 'ks_emitted', 'ks_image')


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit('expected Form TX image path')
    out = ''
    for source in (IMAGE, PORTS):
        check = subprocess.run([str(ROOT / 'form'), '--check', str(source)], capture_output=True, text=True)
        if check.returncode != 0:
            sys.exit(check.stdout + check.stderr)
        out += check.stdout
    seen = set()
    for line in out.splitlines():
        m = re.match(r'checked (\S+) by term(?: axioms: (.*))?$', line)
        if m and m.group(1) in AUDITED:
            seen.add(m.group(1))
            print(f"'KSerial.{m.group(1)}' depends on axioms: [{m.group(2) or ''}]")
    if seen != set(AUDITED):
        sys.exit(f'missing checked declarations: {sorted(set(AUDITED) - seen)}')
    res = subprocess.run([str(ROOT / 'form'), '--eval', str(IMAGE), 'ksTxBytes'], capture_output=True, text=True)
    if res.returncode != 0 or not res.stdout.startswith('('):
        sys.exit(res.stdout + res.stderr)
    expected = byte_list(parse(res.stdout))
    actual = Path(sys.argv[1]).read_bytes()
    if actual != expected:
        sys.exit('Form TX image differs from KSerial ks_image')
    print(f'TX: all {len(actual)} Form bytes match KSerial ks_image')


if __name__ == '__main__':
    main()
