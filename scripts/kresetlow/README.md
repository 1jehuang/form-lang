# Supervisor reset on the paired image

From the repository root, with the existing `.lake/serverless/paired.elf`:

```
scripts/kresetlow/check.sh
python3 scripts/kreset/linked.py
```

The first command builds `X64ResetLow`, audits proof dependencies, checks
`PairedImage.accept` and both TCB layouts on the snapshot, then interprets
`Scrub.reset` with `fetchX`, `next` and `exec1` on two dirty witnesses.
The second separately checks the ELF placement, call targets, exact text and
mutation controls. Neither boots the image.

`Scrub.Low.paired` takes the active CR3 and three live path words from the
admitted ELF with A/D bits set. The low 2 MiB leaf is supervisor RW. `walk`
checks the root walk. The explicit warm-cache contract covers only the two
private pages and the supervisor save page. No cold miss, stale cache or
initial establishment of that contract is proved. `paired` starts at the
`end_service` call boundary with the TCB-derived word pointer, count 1024,
CPL0 and RSP at TOP minus 176 bytes of interrupt frame and 24 bytes of
calls/padding. It does not prove the caller reaches this state.

`execute` constructs 11283 sequential XSteps to the terminal RET, restores
callee-saved registers and RSP, preserves DF and the return word, clears all
8192 private bytes, and preserves all peer private bytes. The six push slots
can retain saved values. `source` agrees outside those slots with the ISA
run from `X64Scrub.safe_run`. Its logical GP is not the physical execution's
R15, which the emitted prologue sets to zero. `tables_preserved` covers both
four-frame table regions. Instruction fetch, RET transfer, asynchronous
interleavings, and the separate accounting-row reset are outside the claim.

`X64RetirePair.completed` covers every run reaching the terminal RET with
the given entry conditions. `both_cleared` gives 22,566 instructions before
the two returns, excluding the intervening supervisor. It proves both private
regions are zero after the second retirement, assuming the switch and peer
do not repopulate already retired bytes. `quota_handoff` relates this low
x86 reset to the word memory used by the serialized `KBootQuota` finish and
stale-reserve steps outside the six ABI scratch cells. It does not derive
hardware execution of the finish routine. The fixture simulates both orders,
checking full 64-bit words across both data and stack pages at each boundary.
