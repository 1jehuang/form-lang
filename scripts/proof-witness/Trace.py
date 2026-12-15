"""Offline development check: python3 scripts/proof-witness/Trace.py TRACE_FILE

Print JSON or exit nonzero. Assumes the pinned paired image and single-instruction
TCG logging. Guest PC visits are observations, not hardware instruction retirements,
UART data, or evidence of completed I/O. Host pointers and symbol labels may vary.
The model charges 1024 comparisons per full REP run including one extra TCG
loop-check visit in the log. An optional post-debug-OUT HLT is outside the model.
"""

import argparse
import hashlib
import json
import re
from typing import Iterable


ROW = re.compile(
    r'Trace 0: 0x[0-9a-f]+ \[00000000/([0-9a-f]{16})/([0-9a-f]{8})/ff022201\]'
    r'(?: [A-Za-z_][A-Za-z_0-9]*)? *\r?\n?'
)
# All guest PCs through debug OUT, each encoded as eight big-endian bytes.
PC_SHA256 = '7a20576df10f580056e5126a14ac76f1e60aa9042988a9139248c9964ed25c2a'
REP = 0x10052C


def validate(lines: Iterable[str]) -> dict:
    """Check every row and return the paired projection or raise ValueError."""
    pcs = []
    runs = []
    for i, line in enumerate(lines):
        match = ROW.fullmatch(line)
        if not match or i >= 28889:
            raise ValueError(f'invalid or extra trace row at index {i}')
        pc = int(match[1], 16)
        if pc == REP:
            if not pcs or pcs[-1] != REP:
                runs.append(0)
            if match[2] != ('0000c890' if not runs[-1] else '0001c890'):
                raise ValueError(f'unexpected REP flags at index {i}')
            runs[-1] += 1
        pcs.append(pc)

    rows = len(pcs)
    hlt = pcs[-1:] == [0x10106A]
    if hlt:
        pcs.pop()
    if len(pcs) != 28888 or pcs[-1] != 0x101068:
        raise ValueError('expected 28888 visits through debug OUT, then optional HLT')
    if runs != [1025, 1025]:
        raise ValueError('expected two contiguous REP runs of 1025 visits each')

    def indices(pc):
        return [i for i, value in enumerate(pcs) if value == pc]

    for i, pc in [(0, 0x100010), (15, 0x100049), (449, 0x10040D)]:
        if pcs[i] != pc:
            raise ValueError(f'expected {pc:#x} at index {i}')
    switches = indices(0x100337)
    # Yield and exit share a handler. Their predecessor PCs distinguish them.
    traps = indices(0x100239)
    if switches != [1233, 1345, 1457, 15062] or traps != [1265, 1377, 1563, 15170]:
        raise ValueError('unexpected switch or handler cuts')
    if [pcs[i - 1] for i in traps] != [0x100230] * 2 + [0x100234] * 2:
        raise ValueError('expected two yields followed by two exits')
    polls, writes = indices(0x101037), indices(0x101042)
    if len(polls) != 119 or writes != [i + 5 for i in polls]:
        raise ValueError('expected 119 paired UART polls and writes')
    if indices(0x101044) != [28670]:
        raise ValueError('unexpected DONE cut')
    done = pcs.index(0x101044)
    yields = [switches[i + 1] - traps[i] for i in range(2)]
    exits = []
    for start, end in zip(traps[2:], [switches[3], done]):
        if pcs[start:end].count(REP) != 1025:
            raise ValueError('expected one full REP run per exit')
        exits.append(end - start - 1)  # one uncharged loop check
    charged = len(pcs) - len(runs)
    if (yields, exits, len(pcs) - done, charged) != ([80, 80], [13498, 13499], 218, 28886):
        raise ValueError('unexpected charged projection')
    if hashlib.sha256(b''.join(pc.to_bytes(8, 'big') for pc in pcs)).hexdigest() != PC_SHA256:
        raise ValueError('guest PC sequence differs from pinned paired trace')
    return dict(rows=rows, trailing_hlt=hlt, rep_visits=runs, charged=charged,
                yields=yields, exits=exits, done=len(pcs) - done,
                polls=len(polls), uart_writes=len(writes))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace_file')
    args = parser.parse_args()
    try:
        with open(args.trace_file, encoding='ascii') as trace:
            print(json.dumps(validate(trace)))
    except (OSError, ValueError) as error:
        parser.error(str(error))
