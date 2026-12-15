# Vertical AVX2: native review obligation

```sh
./form --check FormLang/VerticalReview.form
```

The closed endpoint is `VerticalReview.vVerticalAVX2 : VVerticalAVX2 vCallBytes`.
It checks the following **whole byte string**, not a hash, host disassembly,
search result, assembly listing or generator claim:

```text
c5 fd df da  c5 f5 df ca  c5 f5 df c0  c5 fe 7f 1f  c3
```

This is proof material for an independent review against
`config/review/vertical-avx2-v1.json`, **not** an approved policy, publisher
entry, executable comparison to an external file, or grant of authority.
The interface is `VReview` with a relational bill, not the registered toy
`Released` interface. Only `ReleaseData` and `ReleaseMemory` are imported
from outside the Vertical modules. There is no Lean import, new axiom,
SAT oracle, external truth-table assertion or assumption of optimality.

## What is checked

* `VerticalBits` uses generated bits, 8-bit offsets (LSB first) and 16
  register selectors. `vSolve` eliminates all input triples, including the
  contradiction when B=1 and A=0. The only input equation is `B & A = B`.
  `vCallResult` checks the three destructive VPANDNs. The store result is
  `X & ~A`, and YMM0 is `~(X | ~A) | B`, pointwise across all 256 bits.
* The inline stream-0 literal `c5 cd df cb c5 d5 df c3 c5 fd df c6`
  has A,B,X in YMM6,5,3 and writes M,P in YMM1,0. `vInlineParse`,
  `vInlineOK`, `vInlinePreserved`, `vInlineLower`, `vInlineClient` and
  `vInlineLength` give the steps, non-output register frame and simultaneous
  3-instruction/12-byte minima. This is not a call or a claim about other
  inline layouts.
* `VerticalWire.VProgram` is an inductive byte grammar indexed by final
  tail, outstanding store phase, **actual RBytes**, logic count, register
  transformation and latched value. The four constructors terminate, store,
  prepend VEX2, or prepend VEX3. The inline start is `rNil,vDone`, the call
  start `vRet,vFour`. Only a store changes phase. Its source is sampled
  before the entire suffix. `vRet` is exactly one C3. Nothing consumes
  arbitrary trailing input. Unsupported bytes have no derivation.
* The grammar uses C5 with low r/m or C4 with map 00001, both ignored X/W
  bits free, inverted R/B and vvvv, L=1, pp=01, mod=11. DB/DF/EB/EF are
  VPAND/VPANDN/VPOR/VPXOR. The only memory instruction is canonical C5
  FE/7E 7F with mod=00 and r/m=111, including high source registers.
  `vSummarize` charges at least four bytes per gate without normalizing
  away VEX3 bytes. The store and RET cost 4+1 bytes and 1+1 instructions.
  The bill is static, also the count of completed instructions on this
  normal straight-line path. It is not a micro-op, PMU or cycle prediction.
* `VerticalWitness` puts A, A & mask, X and zero in the initial register
  columns. Three low offset bits realize every legal input triple.
  `vCannot` gives a disagreeing offset for each of 4 gates times 5 by 5
  source choices, **even gifting M**. `VerticalRank` keeps every value
  ever computed in a pool. Initially neither result occurs. After one gate
  P is absent and if M occurs the entire pool is in the gifted set. After
  two, both cannot occur. `vSnapshot` does not charge for remembering M.
  This covers aliasing, destructive updates, all store splits, and arbitrary
  program length. `vAllLower` needs only functional byte behavior on valid
  frames. It selects one legal frame and one vector input, not a compiler
  trace, not safety, and not equivalence to the candidate.
* `VerticalReference` gives separate four-entry bit tables associated to
  opcodes. `vToRef` and `vToModel` simulate all derivations in both
  directions, preserving byte and count indices, register observations and
  the intermediate store. `vReferenceForward` and `vReferenceBack` connect
  the two-output predicate after RAM readback to those traces.
* `VerticalFrame` models fixed translations by physical **bit** labels in
  virtual little-endian order, with a mark and inverse for the destination.
  `VPlaced` requires a correct classification of the output set, inverse
  indices there, and distinct, disjoint return bits. `vPlaced` constructs a
  placement. `vReadback`, `vPreserve`, `vPopTarget` and `vReturns` prove
  the stored bits, all other physical bits preserved, the original 64-bit
  target loaded **after** writing, RSP incremented by eight, and unchanged
  non-RSP GPR projection. `vRecover` derives the functional value from the
  actual memory postcondition, not the other way around.
* `VerticalAccess` and `VerticalEffects` use `RValid` for the unaligned
  32-byte output write and the initialized, aligned 8-byte stack read.
  `VCaller` requires distinct live allocation identities, virtual separation,
  bounds and `RSP = 8*(2*q+1)`. `vCallerSample` uses output 1, RSP 40,
  next RSP 48. `VAttempt` exposes the write upon admission and the read
  only after write success. `vAttemptsExact` gives both directions, including
  nonadmission. `vMemorySafe` does not assume functional correctness.
* `vExactWorld` combines behavior, boundary and access correspondences for
  every byte/count pair. Clocks and static metrics are shared unchanged.
  `vNoTax` constructs the same safe replacement (the original program)
  for all cases, costs and clocks. `vPareto` and `vRejectLarger` use both
  coordinate floors, 5 and 17. The world table is unrestricted. `vNoRuntime`
  exhibits a world pricing odd lengths at two and even lengths at one, where
  a correct longer implementation wins. No runtime-minimum claim follows.
* `VerticalLiteral.vEncode` converts the checked nibble introduction form
  `VEncoded` to `RArtifact`, using a 16 by 16 saturating shift for the
  strict octet bound. `VerticalReview` expresses the canonical limit by the
  graph of 41 doublings from 64. `vNat41` and `vScaleExists` supply the
  witness without expanding a unary numeral of size 2^47. `vAt47` works
  for every such limit. `vCertificate` actually works for any limit >= 49.

## Review boundary

The model is scoped to the enabled Intel SDM 325383-086US and SysV AMD64
psABI 1.0 environment of the review JSON. The following are preconditions,
not results of opcode decoding or discovered properties of this machine:

* 64-bit user mode, AVX and AVX2, OSXSAVE and enabled XMM/YMM state, low
  256 bits of 16 registers only. Entry at byte zero, immutable executable
  bytes, DF clear, ordinary completion, no CET shadow stack, asynchronous
  transfer, conflicting access or faults. No caller CALL, fetch, continuation,
  toolchain, or application-level statement.
* Fixed permitted ordinary RAM translations, exclusive live writable output
  at RDI, a separate initialized readable return slot, valid executable low
  canonical target. A concrete caller must relate its RDI and non-RSP GPR
  projection, physical labels, mark/inverse and RAM bits to these spans.
  Address resolution, permissions, DF and target executability are projected
  preconditions, not a page-table, fault or executable mapping proof. The
  sample uses an abstract all-zero return slot, not a claim that a host
  maps page zero. The bit-label model does not require physical contiguity.
* `VProgram` is the proposed decoding relation. Both sides share byte
  framing, opcode fields, memory framing and prices. Theorems quantify over
  every admitted byte/count pair and cannot choose a smaller charge by
  re-encoding. No uniqueness or equivalence theorem for a separate executable
  parser, Lean decoder, hardware implementation, or publisher comparator is
  assumed or provided. Unadmitted strings have no execution or attempt, not
  a specified hardware fault or a total price for malformed input. The
  relational contract is not a definitional equality to Lean's `policy`.
  A future integration requiring total byte-only prices or `Released` needs
  that additional interface bridge and independent policy review.

## Positive and negative clients

`vLongParse` uses C4 E1 7D DF DA instead of the first four bytes.
`vLongCorrect` proves correctness and `vLongDominated` excludes Pareto
optimality. `vSplitCorrect` moves the store immediately after the first
operation and overwrites its source. `vDestroyed` demonstrates why reading
final YMM3 instead of the snapshot would be incorrect. `vStaleParse`
accepts a first-opcode change DF to DB, but `vStaleWrong` refutes the result
on the legal witness at offset 4. `vRejectStale` distinguishes byte strings
via bit 2 of octet 2. `vRejectDB` rejects the stale review obligation.

For isolated checker controls, copy the Vertical modules plus `ReleaseData`
and `ReleaseMemory` to a private directory. Put `import VerticalReview`
then **one** of the following declarations into a sibling `Control.form`
and run `./form --check` on it. The first is positive. Each subsequent
line was separately rejected at type checking, not merely at parsing.

```text
theorem controlExact : VVerticalAVX2 vCallBytes by term vVerticalAVX2
theorem controlStale : VVerticalAVX2 vStaleBytes by term vVerticalAVX2
theorem controlOpcode : VCallSpec vStaleRun vStaleSave by term vCallOK
theorem controlCount : REq RNum (rLength vLongBytes) vSeventeen by term vCallLength
theorem controlStore : VE VBit (vSplitSave vwCall vwZ vi5) (vSplitRun vwCall vr3 vi5) by term vRefl VBit vO
theorem controlPrice : RLe (vFlipPrice vCallBytes) (vFlipPrice vLongBytes) by term rLeRefl rTwo
theorem controlRet : REq RNum (vNext rTwo) (vSp rTwo) by term rRefl RNum (vSp rTwo)
theorem controlShort : VProgram vRet vFour vCallBytes rTwo vCallRun vCallSave by term vCallParse
```
