# Paired SERVICE quota

From form-lang with the imports, trusted `.lake/build/bin/formcheck`, and paired
ELF already built, run:

```sh
bash scripts/kbootquota/check.sh .lake/serverless/paired.elf
```

Offline, GNU binutils, Python 3.10+, Lean. The runner builds just the proof
under a temporary module root in this directory. It checks a private snapshot
with `scripts/kpages/check.py`, not a separately maintained digest. It never
executes the ELF. `nm` and `objdump` compare the SERVICE sites to the Lean
layout and generated block offsets, including both job+24 scrub pointers,
all eight admission calls, failure branches, readbacks and replay tests.
The linked-body mutants go directly to the existing Lean gate so the outer
pin cannot hide a missing block check. Wrapper mutations test the outer pin.
The stock template has sentinel gas, not admissible requests. The envelope
alone does not validate input words. The suite also tests patched copies
through `--predict`, and separately runs the real Sys programs on dirty memory.

`KBootQuota.paired` uses `PairedImage.accept` and assumes the two gas words
were loaded. For arbitrary other physical words, the successful modeled
lifecycle exists iff both gas words are at most 256. `ingress` uses the
service profile where gas equals code length. Reset clears 14 words, then
A and B each save gas+1, reserve and dispatch slot zero against capacity 257.
B is checked after A, not atomically. Either retirement order scrubs the
1024 private words before finish with the saved charge, checks (0,1,0),
rejects epoch-zero reserve without writes, then dispatches a zero token.
Epoch zero is retired, not the slot. `Held.move` permits unrelated changes
between calls if the row and saved word are stable. `schedule` also covers
keep dispatches. `Call.exact` rules out dependence on scratch for the Sys
decision and memory.

The proof is at serialized call boundaries. Job selection, ABI setup, guard
and store sequence, correct job pointers, protected supervisor state and
when to retire are modeled inputs or wrapper operations. The separate ELF
checks are build-specific evidence, not a decoder, loader, x86 execution or
interrupt proof. No claim about arbitrary CPU behavior, liveness, metering,
rollback, or the number of guest instructions actually consumed.
