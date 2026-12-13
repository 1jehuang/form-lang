# A score-driven right frontier

The old checked corridor uses the same margin `r` at every row. Can we
certify a smaller edge from a value the driver already computes? Yes. No
second LCS pass, new SIMD instruction or input distribution promise is needed.

## Proof

Let `D(i,j)` be the *restricted* prefix distance. Only diagonal moves can be
omitted. Set `E(i,j) = D(i,j) + i - j`. Adding a pattern byte can reduce
`D` by at most one: remove that byte from the alignment, turning its possible
diagonal into an insertion. Adding a text byte can increase `D` by at most
one. Hence in any later row `i >= p` and column `j <= n`,
`E(i,j) >= E(p,n)`. This uses the restricted DP, not knowledge of the answer.

Consider the source `(i,j)` of the **first** omitted diagonal of an optimal
alignment. Its prefix was available. If `j>i`, the eventual return to zero
drift costs at least `j-i` even if the diagonal is free. The total is at
least `E(p,n) + 2*(j-i)`. Given threshold `T=2*r+1`, take the minimum
excess `e` across the active lanes and keep the next block through

```
right = floor(max(0, T-e) / 2)
hi    = min(n, max(previous_hi, p+64+right))
```

Every omitted right diagonal starts with `j-i > right`, so costs more than
`T`. Left omissions still cost at least `2*r+2`. A clipped answer passes
exactly when the true distance is at most `T`. Failure uses the original
safe half-width replay. Stored `score` is `D(p,n)-n` because the unprocessed
suffix after `hi` consists of +1 insertions. The driver computes `e` from
`p + min(score)` and initializes newly exposed carries from `previous_hi`,
not from the new margin. It resets the frontier for each rotation and retry.

[MyersFrontier.lean](../../../FormLang/Experiments/MyersFrontier.lean)
proves the potential inequality, first-exit rule, 64-row cut contract,
`same_retry`, and `driver`. The proof assumes the input to each cut is a
valid lower bound on the restricted excess. Mapping native score registers,
carry slots and driver memory to that recurrence is tested, not proved.

## Limits and negative control

[MyersFrontierLimit.false_accept](../../../FormLang/Experiments/MyersFrontierLimit.lean)
proves that omitting the marker edge `(r,2*r)` can give a wrong answer **at
or below** `2*r+1`, even with arbitrary common trailing padding. It assumes
the main diagonal remains available. The witness uses forward words
`c^r b a^r z^s` and `d^r c^r b z^s`. At lengths 694, 833 and 972 the trial
radii 319, 383 and 447 put the marker at a 64-row boundary. `witness.sh`
rebuilds a negative control in scratch, removing just one column there.
All three surfaces returned 639/767/895 instead of 638/766/894 with this
change. The real path was exact. This rules out blindly shaving a column,
not stronger content-dependent certificates.

## Evidence

Core Ultra X9 388H, CPU 3. Independent forward/reverse holdouts of the
integrated binary, median of eight 51-call group medians (ms). Every output
was checked against scalar DP outside timing. Timers include the shared C++
driver. `--frontier` toggles only the score-driven edge, not the alphabet
shortcut, fallback, code generation or stream layout.

| Words | Fixed right | Score frontier | Saved |
|---|---:|---:|---:|
|72|0.293092|0.286751|2.16%|
|88|1.347180|1.288340|4.37%|
|88|1.458785|1.396775|4.25%|
|72|0.292668|0.286146|2.23%|

The [72-word trace](../gap/REPORT.md) fell from 155,751 to 151,941 vector
steps. The [88-word trace](../gap/HOLDOUT.md) fell from 740,087 to 708,212.
The later full-session 72-word control `79f69ee30fd94dc39da81a20e5abbc6c`
won three of four ABBA blocks, not all four. The integrated leaderboard did
not set an absolute record and the automatic video gate correctly stayed shut.
Additional controls `c3cf4697d63c4667978043f239cb68ea` (72) and
`c3e070fc65e0440382e49b17c9cf7c20` (88) are retained in `../history.jsonl`.

`probe.py` compares a pinned pre-change driver with 1–4 block refresh periods
and speculative extra cuts of 8/16/24/32 bytes (mode 10 + extra), with a
separate post-check and replay. Updating every block saved 2.4%/4.2% cycles
in the first screen. Extra cuts of 24 and 32 lost cycles on both fixtures.
The smaller guesses have no no-extra-retry guarantee. `--left` instead
samples raw discarded carries on the left at strides 1/2/4/8 or uses signed
shifts (16). The best cycle reductions were below 1% and wall time was
inconsistent. These probes are experimental only. See `screen.csv` for the
matched results. PMU cycles include validation; wall times exclude it.

```sh
# From repository root, after preparing the inputs in the parent README
scripts/check-proof.py FormLang/Experiments/MyersFrontier{,Limit}.lean
cd experiments/levenshtein
./frontier/witness.sh
for path in "$words" "$legacy"; do
  taskset -c 3 ./run.sh "$path" --frontier
  taskset -c 3 ./run.sh "$path" --gap
done
taskset -c 3 python3 frontier/probe.py "$words" "$legacy"
taskset -c 3 python3 frontier/probe.py --left "$words" "$legacy"
```
