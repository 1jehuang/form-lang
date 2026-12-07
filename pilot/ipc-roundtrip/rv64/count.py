"""Count completed instructions, not the two attempted, non-retiring ECALLs."""
import re
import subprocess
import sys
from bound import check
from collections import Counter

elf, trace = sys.argv[1:]
expected = check(elf)
sym = {f[2]: int(f[0], 16) for line in subprocess.check_output(['nm', elf], text=True).splitlines()
       if len(f := line.split()) == 3}
start, end, reply = (sym[k] for k in ('a_send', 'a_return', 'b_reply'))
counts = []
pcs = None
for line in open(trace):
    if line.startswith('Trace '):
        match = re.match(r'Trace 0: \S+ \[[^/]+/([0-9a-f]+)/', line)
        if not match:
            raise ValueError(line)
        pc = int(match[1], 16)
        if pc == start:
            if pcs is not None:
                raise ValueError('nested interval')
            pcs, faults = [], []
        if pcs is None:
            continue
        if pc == end:
            if faults != [start, reply] or pcs.count(sym['trap']) != 2:
                raise ValueError('missing expected trap(s)')
            counts.append(len(pcs) - len(faults))
            pcs = None
        else:
            # No self-loop exists in an accepted interval. Reject same-PC retries.
            if pcs and pc == pcs[-1]:
                raise ValueError('repeated dispatch')
            pcs.append(pc)
    elif pcs is not None:
        m = re.fullmatch(r'riscv_cpu_do_interrupt: hart:0, async:0, cause:0*8, '
                         r'epc:0x([0-9a-f]+), tval:0x0+, desc=user_ecall\s*', line)
        if not m or int(m[1], 16) != pcs[-1]:
            raise ValueError(f'unexpected event inside measured interval: {line}')
        faults.append(pcs[-1])
if pcs is not None or len(counts) != 256:
    raise ValueError('incomplete byte sweep')
if set(counts) != {expected} or expected != 175:
    raise ValueError(f'trace/model mismatch or changed cost: {Counter(counts)}, model={expected}')
print('retired guest instructions per full echo (cost: number of samples):', dict(Counter(counts)))
