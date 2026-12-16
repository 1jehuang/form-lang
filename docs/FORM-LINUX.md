# Linux trusted compiler slots

`./form --check FormLang/LinuxExample.form` checks the whole dependency
chain. The main result is `linux_module` in `LinuxTrace.form`. It proves
**forward simulation to the module's return slot**, not execution of the
bootstrap compiler or of an arbitrary ELF file.

## Contract

For a source `Code` with `MRun c init out cost`, supply `LRegular` for a
fixed target field image `T`, file-relative module base, arithmetic modulus,
word limit and mode. Then there is an `LTrace` of silent `LTick`s from the
module base with `init` to `base + 40 * span c` with `out`. The native trace
relation does not consult the source code. `linux_trace` also works for
prefixes. It does not give a cycle count, reflect divergence, or execute RET.

`LRegular` ranges over source-reachable prefixes starting at zero. For each
fetched instruction, `LReady` requires membership of the specific template
in `T` at the scaled PC, valid signed register displacements, and the
applicable live value conditions below. It contains no `LRun` or target
step premise. It is an obligation for a client, **not** a proof that the
production emitter always supplies the image. `linux_demo` constructs the
image, regularity witness and source run for a singleton MOVABS-to-slot-12
module. `LinuxTransfer` uses `Decided` for both arms of each conditional
branch. `LinuxTrace` extends the reachable source prefix at each induction
step, so it does not need a bound on unreachable states.

## What the proofs check

* `LinuxBytes` specifies each five-word slot in increasing address order.
  A field is `(width, positive, negative)`, denoting the little-endian
  representation of their difference. Constant opcodes, ModR/M, SIB, short
  jumps and padding are individual bytes. Only imm64 and rel32 are wider.
  `linux_width_*` checks all nine lengths. `LHome r d` checks `r < 27`,
  `d < 256` and `96 + d = 8*r + (d >= 128 ? 256 : 0)`. `linux_frame`
  bounds the whole eight-byte access within the 216-byte frame.
* `LinuxMachine` gives a restricted x86 prefix semantics. Its rules consume
  concrete fields, sometimes fusing straight-line instructions or a checked
  branch, not source opcode numbers. `LRun` permits arbitrary initial RAX and
  RDX scratch graphs. The other state is an abstract stack bank and selected
  word arena using `IsaBasic` graphs. No source instruction is executed by
  those rules. The rules themselves, including their interpretation of x86
  flags, are the target model, not a verified decoder for the x86 ISA.
* `LinuxAlu` derives literal, ADD, SUB and MFENCE paths. ADD requires
  singleton operands and a bounded sum. SUB requires singleton bounded
  operands. `48 29 d0` computes a modular difference and unsigned borrow.
  `48 19 d2; 48 f7 d2` computes `~(-CF) = CF-1` modulo the word radix.
  `48 21 d0` masks the difference. `rv_mask_result` from `RvBorrow` supplies
  the residue, carry, mask and result witnesses, including underflow. The
  mask is not an assumption of natural subtraction. `linux_wrap` and
  `linux_overflow` show why the natural ADD claim needs a bound. MFENCE
  only preserves state in this sequential model.
* `LinuxMemory` checks `cmp rax,r14; jb +7` before the scaled access. With
  a singleton address below the limit, load and store perform the source
  graph updates. At or above the limit, the three trap proofs reach offset
  365 with unchanged state given the bad-path fixup. Guest stores skip the
  tail for **all** in-range indices, even 9999. Host stores at other indices
  fall through. `linux_dispatch` reaches offset 384 after storing at 9999,
  given the call fixup. Calls and traps are distinct boundary events,
  excluded from silent traces. No command handler effect is assumed.
* `LinuxArena` proves that the compiler's saturating `id - 19` is zero
  below 20 and cannot be zero at or above 20. For guest size `g`, guest
  byte accesses are contained in `[8*3g, 8*4g)`. In production `g=2^24`:
  guest base `0x18000000`, end `0x20000000`. The host base is `0x10000000`
  with twice the limit. The host **can** access guest memory. The isolation
  claim is one-way. These results concern arena-relative addressing and
  store templates, not a proof against all possible host actions.
* `LinuxBranch` and `LinuxFixup` cover `0f 84` and `e9`. RIP is at byte
  20 after the field. The emitter's repeated additions give `40*m`.
  Positive forward uses `40*m-20`, zero uses `-20`, backward uses
  `-(40*m+20)`. `linux_negative_patch` constructs the unsigned subtraction
  witnesses for a sufficient radix. `linux_wrong_self` refutes using zero
  for the self-loop displacement. The cursor guards `p+x <= stop` and
  `x+stop <= p+count` give the corresponding scaled upper and lower bounds
  with `stop = begin+count` and `x=4*m`. The end RET is a valid destination.
  `linux_rel_bound` gives `20+40*cap`, or 5,242,900 at the emitter cap
  131,072, below the signed rel32 limit. `linux_bad_fix` and
  `linux_call_fix` cover the fixed slow-path RIP adjustments of 20 and 36.

## Instantiation and remaining trust

Use modulus `2^64`, mode 0 for admitted IDs 7..19 and mode 1 for 20..63,
with the corresponding R14 limit. The mathematical theorem is parametric.
A physical instantiation additionally needs a faithful single-valued field
image, signed field fit and little-endian packing, aligned immutable code,
ordinary finite singleton data and addresses, and the stated RBP, R14 and
R15 setup. In particular, the host EAX comparison is an address comparison
because the checked host limit is below `2^32`. Full Linux compiler runs
may intentionally wrap ADD or access the port. Such runs are not silently
identified with natural `MRun`.

The [packed module result](FORM-EMIT-LINUX.md) now constructs the fields
and their little-endian sums from the admitted rows, and applies this
trace theorem. Open links include proving that the `bootstrap/linux.form`
loops produce those fields for each accepted record, proving a unique
inverse decoder, proving all installed modules regular, and connecting
the fused prefix semantics to a full x86 machine with native stack, flags,
address arithmetic and memory protection. The entry table, argv/resources,
module invocation, RET, reset, dispatch handlers and Linux syscall effects
are outside the trace theorem. No new axioms or execution interfaces were
added.

## Observed controls (not proofs)

On 2026-12-15 the scratch comparison used `form` SHA-256
`c31432fa1995930ecf87417dcc8f6d5b2090eadcd13b9922060ce5d1231495a9` and
`bootstrap/linux.form` SHA-256
`c76cf179a85983b2286920ee2ae09c552ee9ff8f21660ac2f02ac760bc2c4c59`.
It parsed the checked templates, walked the 64-entry table at file offset
2048, required one match per 40-byte slot and a final eight-byte RET word,
checked disp8 homes, mode, slow targets and aligned in-module branches, and
reconstructed four-word ISA records. A scratch evaluator of the pinned
emitter assignments and jumps on those records and the embedded resources
reproduced all 1,314,784 bytes. This is a round trip, not independent
recovery of the original source compilation.

33 modules, 30,047 slots: 9,249 literals, 5,264 ADD, 4,471 SUB, 1,677 loads,
1,084 guest and 1,465 host stores, 25 fences, 2,634 BZ and 4,178 JMP.
All 27 registers occurred. Another 594 generated slots covered both modes,
every register, maximum literal, self jumps and first/RET targets.

The comparison rejected bit-zero flips at these zero-based slot offsets:
LI 7, ADD 9, SUB 12, load 12 and 16, guest store 24, host store 32,
fence 2, BZ 16, JMP 16. In a copied dependency closure the clean client
checked. Separately changing only the emitted template bytes `01→29` (ADD),
`19→29` (SBB), `07→09` (load JB), `09→07` (host JNE), `e9→e8` (JMP),
`84→85` (JZ) failed type checking at `linux_add`, `linux_sub`,
`linux_load_trap`, `linux_host_trap`, `linux_jmp`, `linux_bz` respectively.
These mutations test disagreement with the models and fixed proof witnesses,
not correctness of the models themselves.
