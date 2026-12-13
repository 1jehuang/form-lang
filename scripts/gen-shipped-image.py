#!/usr/bin/env python3
"""Generate FormLang/Backend/X64ShippedImage.lean data from the linked paired ELF.

Usage: python3 scripts/gen-shipped-image.py .lake/serverless/paired.elf > data.lean
Literal runs are base-256 little-endian Nat literals; repeated bytes (>=8) are runs.
"""
import hashlib, sys
sys.set_int_max_str_digits(0)
d = open(sys.argv[1], 'rb').read()
segs, lit, i = [], bytearray(), 0
while i < len(d):
    j = i
    while j < len(d) and d[j] == d[i]: j += 1
    if j - i >= 8:
        if lit: segs.append(('lit', bytes(lit))); lit = bytearray()
        segs.append(('run', d[i], j - i))
    else:
        lit += d[i:j]
    i = j
if lit: segs.append(('lit', bytes(lit)))
print(f'-- SHA-256 {hashlib.sha256(d).hexdigest()}  size {len(d)}')
print('def segs : List Seg := [')
out = []
for s in segs:
    if s[0] == 'run': out.append(f'  .run {s[1]} {s[2]}')
    else: out.append(f'  .lit {len(s[1])} {int.from_bytes(s[1], "little")}')
print(',\n'.join(out)); print(']')
