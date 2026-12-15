# From four input words to a Linux module trace

`EmitLinuxModule.emit_linux_module` proves forward simulation on the
**constructed** image `eImage R mode m start (span c) base`. There is no
assumption that an output memory contains particular bytes. `m` is input
memory. The program starts at `lPc base 0` and the trace stops at the
address of the module's return instruction, before executing RET.

Run the independent native Form checks from the repository root:

```sh
for n in Word Rows Slots Patch Home Raw Ready Module Events; do
  ./form --check FormLang/EmitLinux$n.form || exit 1
done
```

## Proved contracts

* `EmitLinuxHome` computes the two register sequences `160+8*r` for
  `r<12` and `8*k` for `r=12+k`, `k<15`. It proves the increments and
  reset threshold and constructs `LHome r d` for every generated index
  below 27. The signed debt equation is relative to RBP at bank byte 96.
* `EmitLinuxWord` and `EmitLinuxRows` use bounded digits, not opcode tags.
  For the binary interpretation take `EPow R`, i.e. `R n = powI n` for
  generated `n`. `e_powers` supplies the instance, `e_counts` and `e_incr`
  separately derive the `EScale` and `EIncr` arithmetic hypotheses used
  by the trace theorem. The latter two alone do **not** imply binary
  powers. Keeping `R` symbolic avoids normalizing a unary `2^64` term.
  `e_shift` exchanges a repeated doubling schedule and the corresponding
  place value. `eLo` uses 24 bits and `eHi` uses 56 (24 plus 32).
* `eOct` denotes the sum of the eight byte contributions with weights
  `2^(8*i)`, low first, with terms 3 and 7 collected last. `e_low`
  exchanges terms when adding the low displacement to a nonzero top
  byte. Each `en...` name labels a production decimal constant. Its **term**
  is a little-endian digit polynomial, not a decimal parser. `EWord`
  relates that natural-number value to eight bounded bytes, an aligned
  bounded 64-bit literal, or an upper four-byte polynomial plus a signed
  rel32. The signed case checks either `raw = u < 2^31` or
  `0 < v <= 2^31`, `v + raw = 2^32`, `raw < 2^32`.
* `EmitLinuxPatch` proves both saturating subtractions for
  `(2^32 + target) - ip - size`, including the target equation, from
  `target < ip+size < target+2^31` and generated operands. This is a
  conservative range that excludes the extreme negative endpoint.
  `e_forward` and `e_back` connect `LinuxFixup.lDistance` to the
  production positive and nonpositive patches. A zero forward magnitude
  uses `-20`, not zero. Negative branch arithmetic uses target 0, ip 20,
  size `lDistance m`. Bad and dispatch use `(365,20)` and `(384,36)`.
* `EmitLinuxSlots` proves five consecutive words, including skip bytes
  and zero padding, unpack into the existing `LinuxBytes` fields. The
  same `EUnpack` is used for every path. `EmitLinuxRaw.EEmit` gives the
  successful-path graph on canonical four-word records (opcodes 0..7,
  guest/host store, all three branch cases). `ESlot` composes it with
  unpacking through an existential packed tuple. Neither `LRun` nor
  source-step evidence is part of this graph.
* `EmitLinuxReady.e_ready` constructs the tuple and its membership in the
  course of eliminating `EAdmit`. `EmitLinuxModule.e_placed` obtains the
  input reads from `At m start (assemble c)` via `Field` at `start+4*p+j`.
  `eImage` is the least table closed under these reads and `ESlot` at
  `base+40*p`. `emit_linux_regular` derives `LRegular` for this table and
  `emit_linux_module` applies `linux_module` to `MRun c s t x`.
* `EmitLinuxEvents` gives separate non-silent clients: out-of-range load
  and both store paths reach `lBad` without the memory access (event 2).
  A host write at word 9999 reaches `lDispatch` after the write (event 1).
  `emit_demo` executes record `(0,12,0,0)` from its packed slot.
  `emit_no_256` refutes omitting the reset and `emit_no_zero_patch`
  rules out a zero rel32 for a jump to self.

## Scope of the guarantee

`Image c` and assembly placement are required. `ELive` quantifies over
reachable source prefixes, not all states. `EAdmit` requires supported
instruction forms, register homes (constructible by `emit_home`), the
specified live register results and arithmetic bounds, addresses below
`lim`, quiet host stores, and the stated signed reach bounds. Mode 0 is
guest, 1 host. To model actual placement, take the module's file-relative
base, the selected arena limit, and binary powers as above.

The word equations are bit-accurate as bounded little-endian field sums
under that interpretation. `LRun` consumes fields, **not** independently
fetched individual bits. This is existential forward simulation, not a
unique inverse decoder or an equivalence for every possible interpretation
of a packed word. The proof does not execute the Sys text of
`bootstrap/linux.form`, derive its decimal token values, prove its whole
validation loop accepts (module IDs, cursor lengths, jump bounds, dead
records), or prove final memory writes and ELF serialization. In particular,
executability of a source prefix is not a validation certificate for the
rest of a file. The model stops before the OS loader, physical x86 decoder,
entry, RET, dispatch body, exit syscall, and resource copy. No primitive,
axiom, release profile or host change is involved.

## Observed controls, not additional proof premises

The RV64 reference adapter in `scripts/native-build.py` built the actual
`linux` kernel from `bootstrap/native.elf` in a private directory.
`bootstrap/linux.form` SHA-256:
`c76cf179a85983b2286920ee2ae09c552ee9ff8f21660ac2f02ac760bc2c4c59`.
The fixture used two modules, 7 then 22, each with word count 48 and the
following records in order, then module ID 0 and resource length 0:

```text
0 12 0xfedcba9876543210 0
1 0 12 26
2 26 11 0
3 12 26 0
4 0 26 0
5 0 0 0
6 12 0 0
6 1 0 1
6 26 1 2
7 0 0 0
7 1 10 0
7 0 1 0
```

Pack each entry as a little-endian unsigned 64-bit integer and call
`stage(backend, frame, FORM, 800000)`. The 3,536-byte output had SHA-256
`f7227469ff75f765211c9d7217ca6f90c6e0f9a1971cb50d0969e60ddcd2c0bc`.
Both entry table values, all 24 slots starting at offsets 2560 and 3048,
and both 8-byte RET rows agreed with independent instruction-byte assembly
using `(8*r-96) % 256` and signed little-endian target-minus-next-RIP.
The produced x86 file was not executed.

Replacing the record list by each singleton below (word count 4) gave no
output: `(8,0,0,0)`, `(0,27,0,0)`, `(0,0,0,1)`, `(6,0,2,0)`,
`(7,1,0,0)`, `(7,1,1,0)`, `(7,0,2,0)`, `(5,1,0,0)`.

| Isolated production mutation | Changed bytes | First file offset |
| --- | ---: | ---: |
| 24 doublings to 23 | 20 | 2607 |
| bad 365 to 366 | 4 | 2696 |
| dispatch 384 to 385 | 1 | 3240 |
| positive `distance - 20` to `distance - 19` | 4 | 2856 |
| ADD base 19572718153236808 plus one | 2 | 2608 |

Separate scratch proof mutations all failed `./form --check`: ADD base
first digit `48` to `49` at `ew1`, ADD destination `eHi` to `eLo` at
`e_pack_Add`, `p` to `succN p` in `eOff` at `e_negative`, and MOVABS
reserved word 0 to 1 in the client statement at `emit_demo`.
