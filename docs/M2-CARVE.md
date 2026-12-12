# M2: `form_carve` boot certificate

`FormLang.Sys.KCarveX64` uses the existing `KCarve.carve`, not a new allocator.
`carve_srun` constructs both safe paths and uses `Steps.det` to identify their
state and cost with `carve_isa`. `arguments` identifies RDI, RSI, RDX, RCX and
R8 with the cursor index, remaining index, request in bytes, address-output
index and flag index. `carve_sysv` applies `wrapper_sysv` to the concrete
`fnCode carveCode 0` program. It proves the return slot and SysV return
projection, and relates final window memory to the **same** ISA state.

| Path | Form instructions, loads, stores, branches, flushes | X64 body | X64 through last pop |
| --- | --- | ---: | ---: |
| Fit (including zero and exact fit) | 11, 2, 4, 1, 0 | 26 | 39 |
| Rejection | 6, 1, 1, 2, 0 | 13 | 26 |

`XSteps` counts seven prologue instructions and six pops in addition to the
body. It stops at instruction index 43. `ret` is projected separately, not
counted. These are model steps, not cycles. A fit returns the old cursor in
memory, advances it, subtracts the request from remaining and sets the flag.
A miss writes only zero to the flag. ISA registers outside 16 to 18 are
preserved. This is not a claim that all native caller-saved registers survive.

## Scope

* `Separate` requires four distinct word indices. `Fits64` bounds the request
  and exclusive end. `Accessible` puts all four words in the direct-map window
  outside the wrapper frame. Homed registers and window memory must agree and
  hold representable words. Assume SysV entry, valid stack and return address,
  with model RSP at least `KBASE + 48`.
* The boot fixture uses low virtual addresses. The backend window requires
  `KBASE ≤ 8 * index` at base zero. The theorem does **not** instantiate that
  hypothesis with the fixture's low addresses or prove page translation,
  interrupts, the assembly adapter, ELF loading or physical CPU execution.
* `lower_ok`, `encoded`, `decoded` and `exactObject` connect the same program
  to the production `object "form_carve"` expression and a pinned 150-byte
  literal. `Invoke.Decodes` covers instruction lengths, decoder results and
  relative branch destinations. The decoder and execution model are separate.
  The audit reports only `propext`, `Classical.choice` and `Quot.sound` or a
  subset. No native decision oracle is used.

## Linked check and reproduction

`qemu.sh` builds the proof and exports the literal and 44 instruction offsets
once per invocation. Before every launch, including spinner, `check-carve.py`
requires a unique global function of the exact size in executable `.user`,
a matching file-backed RX load, identical bytes at the symbol and matching GNU
objdump boundaries in **both** `kernel` and `boot.elf`. The entry address must
survive conversion. No reference comes from the supplied payload. This is a
host check using trusted build tools, Python 3 and GNU binutils, not a verified
ELF parser or a certificate for other code in the image.

From the repository root with Lean and QEMU available:

```sh
lake build FormLang.Sys.KCarveX64 FormLang.Architecture.BootDispatch
d=$(mktemp -d)
lake env lean --run scripts/formrace/emit.lean "$d/payload.o"
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o"
bash scripts/formboot/qemu.sh "$d"
bash scripts/formboot/qemu.sh "$d" spinner
```

For a same-size negative control, change the REX prefix at offset 10 in a
private copy. The next invocation must fail with `form_carve+0xa` before QEMU:

```sh
objcopy --dump-section .text="$d/text" "$d/payload.o" "$d/original.o"
printf '\x4d' | dd of="$d/text" bs=1 seek=10 conv=notrunc status=none
objcopy --update-section .text="$d/text" "$d/original.o" "$d/payload.o"
bash scripts/formboot/qemu.sh "$d" spinner
```

`scripts/formboot/test.sh` checks both empty and same-size altered payloads before QEMU.
