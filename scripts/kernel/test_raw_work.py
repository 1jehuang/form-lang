"""Scoped regression: pass fixtures directory and expanded raw.json or reports directory (kernel1, fip1, machine1) plus Binder path. Use --tenant instead of Binder for form-fip/form-tenant with fip1/tenant1."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import time

checker = Path(__file__).with_name('check-raw-work.sh')
reports = Path(sys.argv[2])
profiles = {} if reports.is_dir() else {r['path']: r for r in json.loads(reports.read_text())}
cases = [('form-kernel.elf', 'Entry', 'kernel1'), ('form-fip', 'fip/FpEntry', 'fip1')]
if reports.is_dir() and sys.argv[3] == '--tenant':
    cases = [cases[1], ('form-tenant', 'tenant/TenantEntry', 'tenant1')]
elif reports.is_dir():
    cases.append((str(Path(sys.argv[3]).resolve()), 'machine/BindHost', 'machine1'))
for image, source, name in cases:
    original = (Path(sys.argv[1]) / image).read_bytes()
    if reports.is_dir():
        report = (reports/name).read_text()
        tape = report.split(' effects=', 1)[1].split()[0]
    else:
        profile = profiles[f'scripts/kernel/{source}.form']
        tape = profile['tape']
        report = f"machine module=1 sha256={profile['sha256']} effects={tape}\n"
        report += ''.join(f'raw {key} module=1 pc={pc}\n' for key, pc in profile['exports'].items())
    with tempfile.TemporaryDirectory() as tmp:
        elf, work = Path(tmp)/'elf', Path(tmp)/'work'

        def check(label, data=original, text=report, accept=False):
            elf.write_bytes(data)
            work.write_text(text)
            start = time.monotonic()
            result = subprocess.run(['bash', checker, elf, work], capture_output=True, text=True)
            print(image, label, round((time.monotonic()-start)*1000), 'ms',
                  (result.stdout + result.stderr).strip())
            if (result.returncode == 0) != accept:
                raise AssertionError(label)

        check('positive', accept=True)
        check('truncated', text=report.replace(tape, tape[:-1]))
        check('wrong export', text=report.replace('\nraw ', '\nraw bogus', 1))
        check('wrong PC', text=report.replace('pc=', 'pc=9', 1))
        check('digest', text=report.replace('sha256=', 'sha256=0', 1))
        if name == 'kernel1':
            # ELF32 Multiboot text starts at offset 0x1000. Exercise the
            # actual immediate octets, not just the read effects or names.
            for base, port, other in ((0x16bf, 0x64, 0x60), (0x16c7, 0x60, 0x64)):
                if original[base:base+8] != bytes((0xb8, 0, 0, 0, 0, 0xe4, port, 0xc3)):
                    raise AssertionError('missing keyboard adapter')
                changed = bytearray(original)
                changed[base+6] = other
                check(f'wrong port {port:#x}', changed)
        if name == 'machine1':
            entry = int.from_bytes(original[24:32], 'little') - 0x400000
            for label, offset in [('entry', 24), ('mode', 4), ('call', entry+10),
                                  ('argument', entry+38), ('return', entry+43)]:
                changed = bytearray(original)
                changed[offset] ^= 1
                check(label, changed)
            check('arity', original.replace(b'fk_4_bindIO', b'fk_3_bindIO'))
            check('wrong graph', text=(reports/'fip1').read_text())
            check('restored', accept=True)
            continue
        if name == 'tenant1':
            check('FIP ledger', text=(reports/'fip1').read_text())
            check('arity', original.replace(b'fk_3_tenantRead', b'fk_2_tenantRead'))
            check('module', text=report.replace('module=1', 'module=2'))
            check('effect order', text=report.replace(tape, 'er' + tape[2:]))
            for offset in [24, *range(0x1000, 0x1040)]:
                changed = bytearray(original)
                changed[offset] ^= 1
                check(f'byte {offset:#x}', changed)
        elif name == 'fip1' and sys.argv[3:4] == ['--tenant']:
            check('tenant ledger', text=(reports/'tenant1').read_text())
        swapped = bytearray(original)
        index = 0x100c if source == 'Entry' else 0x103d
        if name == 'tenant1':
            index = 0x102f  # swap adjacent xor instructions
        size = 1 if source == 'Entry' else 2
        swapped[index:index+2*size] = original[index+size:index+2*size] + original[index:index+size]
        check('swap', swapped)
        if source == 'Entry':
            for label, offset in [('REP', 0x15a5), ('FP', 0x166e), ('mode', 0x111f),
                                  ('padding', 0x1215), ('call', 0x1207)]:
                changed = bytearray(original)
                changed[offset] ^= 1
                check(label, changed)
        check('restored', accept=True)
