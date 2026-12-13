# Static paired formboot user access gate

From the form-lang root (use `bash scripts/serverless.sh` only if the ELF is absent):

```sh
lake build formcheck
python3 scripts/kpages/check.py .lake/serverless/paired.elf
python3 scripts/kpages/test.py .lake/serverless/paired.elf
printf 'import FormLang.Sys.KBootPages\n#print axioms FormLang.Sys.KBootPages.linked_no_cross\n' | lake env lean --stdin
```

Replace the positional path with the exact ELF to check, including after input
patching. Use only the same immutable snapshot after success. The host gate runs on the patched private copy before every paired QEMU boot. Nonzero
exit means do not use the image. Build the native Lean executable from trusted sources
before checking. `check.py` invokes `.lake/build/bin/formcheck`, never Lake or
an interpreter at request time. Neither the executable alone nor `Check.lean`
checks the external ELF envelope. The development suite compares both forms
on patched jobs and rejected inputs.

## What is proved

`linked_no_cross` quantifies over byte arrays accepted by the executable Lean
`accept`, both jobs, all linear and physical byte addresses and all three
access kinds. Starting at the selected job's actual CR3 word, no successful
CPL3 read, write or instruction fetch in `Walk` reaches **either** peer data
or peer stack, even through a different virtual address. `confinement` is
stronger: the only possible targets are the shared 0x200000 page (no write)
and the current job's two pages (no fetch). Thus no user access to page tables,
job records or other kernel memory either. Apply per translated byte of a
multi-byte operation. This is not a proof of successful execution or of fault
priority. Runtime probes witness text fetch, data read/write and top stack
byte write in the relation for each root.

`Walk` follows physical pointers from little-endian 64-bit entries using
bits 47:39, 38:30, 29:21 and 20:12, PFN bits 51:12, and the page offset.
It requires P and U/S throughout, RW for stores and clear NX for fetches.
It allows PS termination at PDPT and PD. `step` proves neither can terminate
a successful user walk here, including the supervisor 2 MiB identity alias
(PDE 0 = 0x83). Omitting canonicality and reserved-bit faults overapproximates
success. `checked` extracts every indexed equality from the executable check,
including unused slots, not just the expected user translations.

## Linked boundary

The Python wrapper reads once and pins SHA-256 of the entire file with only
the following ranges masked in a **copy**. The unmasked original goes to Lean.
The first four pages per row are checked word-for-word by Lean, as is job+8.
Only the first 259 words at data are free inputs (not an input validator).

| job | root physical | root file | data physical | stack physical | job physical | data VA |
|---|---|---|---|---|---|---|
| A | 0x103000 | 0x4000 | 0x107000 | 0x108000 | 0x109000 | 0x201000 |
| B | 0x10d000 | 0xe000 | 0x111000 | 0x112000 | 0x113000 | 0x202000 |

Both stacks use VA 0x204000. The pinned ELF32 second PT_LOAD maps file
[0x2000,0x18000) to physical [0x101000,0x117000) with equal file/memory size.
The other loads start at physical 0x100000, 0x117000 and 0x200000 and do not overlap.
The envelope binds headers, multiboot entry, boot controls, resume code,
other job fields, payload and symbols. It is intentionally build-specific.
The paired quota build (105836 bytes) is pinned. Before input patching its
SHA-256 is `583088f231ac1b479f028ffdd746107b2d4659f4fc031f17b7311d5be1ae2ccc`.
Supervisor-only NX huge pages at 4 and 6 MiB hold CUR and the two quota rows.

For a new build, review `readelf -lW`, `nm -n`, linked boot/resume instructions
and the above offsets before authorizing any new masked digest. Never derive
an allowlist from the candidate at check time.

## Trust and exclusions

Assume faithful ELF loading and ordinary non-aliasing RAM, trusted checker
runtime/toolchain and SHA-256 binding. The proof does not verify ELF loading,
instruction decoding or the scheduler. Assume trusted supervisor code selects
the correct job and loads its CR3, maintains CPL3 isolation and four-level
long-mode paging with NXE, no PCID/global stale translations, single CPU and
static mappings (hardware A/D updates do not affect tested permission or
address bits). The exact checker is for pre-boot bytes, not live A/D-mutated
RAM. Assume no DMA or other external modifications. This concerns direct
architectural user translations, not supervisor-mediated copying, implicit
hardware metadata accesses, register leakage, speculation, timing, availability
or general information-flow security. Treat the whole shared code page,
including any loader tail, as public and free of secrets.

`test.py` requires two accepts and 19 specific rejects on separate copies:
14 through Lean (peer aliases, permission changes, huge pages, redirected and
unused entries, swapped job roots), four envelope failures (load address,
initial CR3, NXE, job pointer), one truncation. A checker crash is not a pass.
