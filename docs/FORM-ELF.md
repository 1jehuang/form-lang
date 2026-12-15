# Constructing and reloading a native ELF in Form

Check `./form --check FormLang/ElfReference.form` and `./form --check FormLang/ElfGuard.form` from the repository root. For checked publication see [FORM-HANDOFF](FORM-HANDOFF.md).

`elf_reference` takes `EqN r h256`, a lowering witness `RvLowerA d src c`, and `LeN (rvLength c) (elfMax r)`. It supplies a boot region with both `ElfReference` (structure) and `ElfFixed` (bounded words and length), plus `ElfNative` for that same region and chunk. The caller supplies neither an image nor a reload witness.

## Layout

A cell is four little-endian bytes. For `n = rvLength c` the file has `5120 + n` cells. The single load segment starts at file offset 4096, with entry and load address `0x80000000`. Both segment sizes are `4 * (4096 + n)` bytes, excluding the header page.

| File byte offset | Cells | Contents |
| ---: | ---: | --- |
| 0 | 1024 | 30 header cells, then 994 zero cells |
| 4096 | 512 | 60 boot instructions, 452 zeros |
| 6144 | 512 | 200 handler instructions, 312 zeros |
| 8192 | 1024 | Root table, nonzero entries 1 and 2 |
| 12288 | 1024 | Middle table, pointer at 0 and 63 large pages |
| 16384 | 1024 | Leaf table, UART at 8, data sequence resumes at 9 |
| 20480 | n | Lowered words including the final ECALL |

`elf_guard_exact` proves that the two saturating subtractions sum to zero exactly for `1 <= n <= 241664` at radix 256 and natural `n`. `elf_empty_reject`, `elf_full_accept` and `elf_excess_reject` cover the endpoints. The lowering already gives a terminal cell, hence positivity.

`ElfReload` includes the pack relation, byte validity, size guard, aligned decoding back to the entire cell sequence, payload placement in both units and exclusive ends. `ElfRvFetch` equates lookup at decoded cell `5120 + p` with the numerical RV word graph at each natural `p`, in both directions. `ElfLast` locates `0x00000073` at the last payload cell. This is a byte and fetch result, not execution of the monitor, page translation, or validation of an arbitrary input ELF.

## Observed image checks

A scratch comparison evaluated the header rows with the observed segment size, decoded the stub nibble arguments in concatenation order, filled the gaps and expanded the PTE starts and strides. Against committed Git blobs, all 20,480 prefix bytes matched in each case. Both ended in `73 00 00 00`.

| Image | Blob prefix | File bytes | Payload cells |
| --- | --- | ---: | ---: |
| `bootstrap/native.elf` | `92c2631541ba` | 42700 | 5555 |
| `bootstrap/seed.elf` | `ae819c9af25c` | 25708 | 1307 |

This comparison does not establish a lowering witness for either payload. In scratch copies the checker rejected independent edits to a boot nibble, ELF magic, UART entry, lower guard bound and decoded fetch offset. These controls test the existing proof terms, not the impossibility of proving a different format.
