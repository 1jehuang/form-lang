# AVX2 UTF-8 carry synthesis

Run `uv run search.py > results.txt` with an OpenCL GPU, then `uv run check.py`.
The latter independently checks all reported hits, not completeness. Neither
script times CPU kernels. The first line of the capture identifies the GPU.

Contract: for all byte predecessors `q = input[i-2]`, `r = input[i-3]`,
produce a byte containing only the carry bit when `q >= 224 || r >= 240`,
zero otherwise. Search `merge(a(q, i), b(r, j))`, with 18 ordered byte
operations per gate and both constants ranging independently over 0..255.
Operands are in the listed order (ANDNOT complements its first operand).
Screen on boundary points and axes, then check surviving bits on the entire
product. Reject as soon as no bit can work. A program is exact if all bits
other than its one carry bit are always zero. Otherwise AND with one reported
valid bit costs another gate. Non-sign bits require permuting classifier bits.

Observed: 0 exact and 420 masked programs among 382,205,952. No shorter
sequence observed in this grammar. This excludes neither other expression
trees nor fusions with the pair classifier. No hardware speed claim.

For a drop-in sign-bit variant use `vpavgb(r,15)` in place of
`vpsubusb(r,112)`. The rounded average `(r+16)>>1` in widened arithmetic
crosses 128 at 240. This reuses the nibble mask, saving a broadcast and one
live constant. Similarly `vpavgb(q,31)` crosses 128 at 224. Either or both
substitutions work with OR, unsigned max or signed min followed by AND 128.
The four-operation hot-loop count stays unchanged. Recheck lane semantics,
differential tests and timings before changing the emitter.
