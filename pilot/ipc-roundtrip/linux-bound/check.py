"""Pinned RV64 Image audit. No dynamic path or runtime admission inferred."""
import hashlib
from pathlib import Path
import subprocess
import sys

PIN = '08f6dbe2dd3b1b411e26b65c27b89f780e8af5d3d0ef4cde84a9f3291e2440f2'
ENTRY, CALL, CONT, SRET = 0xa6efb0, 0xa6f0f8, 0xa6f0fa, 0xa6f166
LINEAR = set('add addi addiw andi auipc csrr csrrc csrrw csrw ld lui mv sc.d sd slli'.split())
# Outcomes follow from nonzero kernel TP, scause=8, table size and SPP=0.
EDGE = {0xa6efb4: ('bnez tp, 154', True), 0xa6f0cc: ('bgez s4, 14', True),
        0xa6f0f0: ('bgeu t0, t2, 12', False), CONT: ('j 12', True),
        0xa6f10c: ('bnez s0, 12', False)}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def check(image, listing):
    require(hashlib.sha256(image).hexdigest() == PIN, 'Image digest')
    rows = {}
    for line in listing.splitlines():
        addr, raw, asm = line.split('\t')
        p, b = int(addr, 16), bytes.fromhex(raw)
        require(p not in rows and b == image[p:p+len(b)], 'offset/bytes')
        require(len(b) == (4 if b[0] & 3 == 3 else 2), 'instruction length')
        rows[p] = (b, asm)
    inputs = '\n'.join(' '.join(map(hex, b)) for b, _ in rows.values())
    proc = subprocess.run(['llvm-mc', '--disassemble', '--triple=riscv64', '--mattr=+c,+a,+m,+zicsr'],
                          input=inputs, text=True, capture_output=True, check=True)
    decoded = [' '.join(s.split()) for s in proc.stdout.splitlines()]
    require(not proc.stderr and decoded == [s for _, s in rows.values()], 'LLVM decode')
    visited = set()

    def walk(p, stop, terminator):
        count = 0
        while p not in visited:
            visited.add(p)
            b, asm = rows[p]
            count += 1
            if p == stop:
                require(asm == terminator, 'terminator')
                return count
            if p in EDGE:
                expected, taken = EDGE[p]
                require(asm == expected, 'edge')
                if taken:
                    p += int(asm.split()[-1]); continue
            else:
                require(asm.split()[0] in LINEAR, 'unmodelled control flow')
            p += len(b)
        raise ValueError('reused instruction')

    entry = walk(ENTRY, CALL, 'jalr t1')
    ret = walk(CONT, SRET, 'sret')
    require(visited == rows.keys(), 'unused rows')
    return entry, ret


if __name__ == '__main__':
    e, r = check(Path(sys.argv[1]).read_bytes(), Path(__file__).with_name('blocks.tsv').read_text())
    print(f'Conditional only: entry={e}, return={r}, entry-only interval={3*e}, '
          f'interval including both caller returns={3*e+2*r}')
