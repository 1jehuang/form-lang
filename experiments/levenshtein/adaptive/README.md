# Checked narrower corridor and deferred carries

**Default on the three Form benchmark surfaces.** The fixed-radius proof
in `MyersCorridor` still supplies the fallback. For an equal-length suffix
of at least 512 bytes per word, try `r = floor(0.46 n)` in each rotation.
Only accept if every active pair's restricted score is at most `2r+1`.
The restricted optimum is an upper bound on the true optimum. Leaving the
band and returning would require at least `2r+2` edits. Thus even a single
uncertified lane forces a restart at `floor(n/2)`, retained for the rest of
the suffix. A bad prediction costs at most one extra rotation, not one per
pair. Scratch is overwritten from the first block on replay. No byte
distribution assumption is needed. `MyersHamming.checked_trial` proves the
mathematical test and fallback, not the driver or native code.

## Radius screen

In `probe.py`, use the pre-adaptive driver (`2c14974`) and restore normalized
carries. Measure mismatch counts by AVX2 comparison and take the maximum
Hamming distance across the rotation, or try several fractions with fallback.
This exploratory screen retries independently in each rotation. CPU 3,
median user cycles per call including validation (six 17-call groups).

| Policy | 72 words | 88 words |
|---|---:|---:|
| Fixed 50% | 859199 | 4033550 |
| Hamming | 856738 | 4004420 |
| Checked 47% | 847361 | 3931880 |
| Checked 46% | 844341 | 3905765 |
| Checked 45% | 838907 | 4095375 |
| Checked 44% | 1187375 | 6650510 |

46% was the fastest trial that improved both fixtures. These are tuning
inputs, not evidence of an optimal radius for other distributions.

## Carry representation

`carry.py` compares normalized masks (0), computing shifted negatives by
parity alongside the outgoing masks (1), storing both raw masks (2), and
both changes (3). The previous [raw-mask trial](../encoding/README.md)
was before banding. Here we include overlapping windows and adaptive
clipping. Only bit 63 of each stored lane is live. Shift after loading
instead of before storing, so discarded left-edge slots never need
extraction. The two zeros for newly exposed right-edge slots still decode
to +1. This changes private scratch contents, not output or allocation.
Fused in-register blocks and narrow single blocks are unchanged.

| Mode | 72 cycles | 88 cycles |
|---|---:|---:|
| 0 | 844100 | 3916020 |
| 1 | 858045 | 3987180 |
| 2 | 831041 | 3813775 |
| 3 | 852758 | 3941195 |

Raw alone won a reversed-link retest too. Historical compressed layouts
need full sweeps because their byte stride differs from the corridor's.

## Combined comparison

In-process ABBA, four rounds, median of eight 17-call cycle averages and
eight 51-call wall medians per side. Wall timing excludes validation. The
control uses normalized storage and fixed 50% within the matched driver.

| Words | Control cycles | New cycles | Control ms | New ms |
|---|---:|---:|---:|---:|
| 72 | 860402 | 833554 | 0.30831 | 0.32050 |
| 72 reversed link | 861078 | 833998 | 0.36153 | 0.34959 |
| 88 | 4034770 | 3811865 | 1.23055 | 1.16141 |
| 88 reversed link | 4051120 | 3823700 | 1.22905 | 1.16204 |

The 72-word wall result changed sign. Cycles fell about 3.1% and 5.5%
respectively. A separate normal `--gap` run on CPU 3 measured x86! medians
of 0.23876 and 1.06687 ms (33 calls). Do not attribute differences between
separate runs to the optimization. All three 10,885-byte sections matched,
as did each distance versus scalar DP. Active vector steps fell from the
prior fixed-band 167252/789938 to 164093/763613. These are local observations.

```sh
# From repository root, using the two parent README fixtures.
scripts/check-proof.py FormLang/Experiments/MyersHamming.lean
cd experiments/levenshtein/adaptive
files=(../../../levenshtein-words.txt ../../../input.txt)
taskset -c 3 python3 probe.py "${files[@]}"
taskset -c 3 python3 carry.py "${files[@]}"
COMBINED=1 taskset -c 3 python3 carry.py "${files[@]}"
RETEST=1 COMBINED=1 taskset -c 3 python3 carry.py "${files[1]}" "${files[0]}"
```
