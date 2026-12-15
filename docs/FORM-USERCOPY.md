# Native UserCopy from index zero

```
./form --check FormLang/FailureCopy.form
./form --check FormLang/FailureCopyReturn.form
```

`uc_contract u bad s d b n` constructs one of two returns. `u` supplies
immutable words, `bad` marks faulting addresses (their values are ignored),
`s` and `d` are bases and `b` is the original destination. Supply `IsCount`
for `d` and `n` and `ProbeUC bad s`, a decision between fault and nonfault at
each generated source offset. This is the case split provided by Lean's
`Option`, not an assumption about which load fails. Apply the theorem to a
proposition and two continuations:

* `FullUC`: the stop index is `n` and the remainder is zero.
* `PartialUC`: a generated `j < n` faults at `s + j`. The remainder is
  `succN r` for generated `r`, with `(succN r) + j = n`.

Both supply `ResultUC` for the **same** memory as the return. `uc_total`
needs only a mapped interval instead of the probe. `uc_first_fault` needs
only a mapped prefix of length `j` and a fault there, for a request of
`(succN r) + j`. Neither requires decisions about later loads.

## Why the postconditions hold

`PrefixUC` starts with the graph of `b`. A successful loop iteration reads
`u (s + i)` after excluding a fault, writes it at `d + i` using `putUC`,
and increments `i`. The graph has no copy or frame postcondition in its
rules. `uc_progress` extends the request by one, retaining an earlier fault
and increasing its remainder or extending a complete prefix by one probe.
`uc_reach` separately constructs any mapped prefix.

`uc_copied` and `uc_frame` induct on that execution. At every generated
`m < j` the source is mapped and the read at `d + m` is exactly its word.
`uc_distinct` prevents later stores from changing that read. For any `x`
distinct from all those destinations the read remains `b x`. `ExactUC`
proves existence and uniqueness of the read, not just a conditional value.
`uc_result` transfers both properties to every return of this graph.

`uc_success` branches directly at equality. `uc_fixup` constructs the
`FailureFixup.ucFault` observation at PC 1 and the `ucTable` edge to PC 4,
keeping the prefix memory. `MinusUC` cancels successors until the index is
zero. `uc_minus` proves it computes the indicated remainder from the sum,
independently of the prefix construction.

## Correspondence limits

These are the mathematical word, first-fault and return claims of
`Failure.lean`'s `UserCopy.spec_props`, `uc_contract` and `uc_total` at
initial index zero. Interpret natural inputs, addresses and words as generated
`Count`s. The proofs treat word payloads opaquely. The destination is a read
relation, not function equality. The loop fuses successful instructions and
factors the length check out of each prefix: a prefix ending at `j ≤ n`
uses only earlier indices. This is not a simulation proof for Lean `run` or
`spec`, arbitrary initial indices, explicit temporary registers, instruction
fetch, the `4*n+3` fuel bound of `uc_run`, or an ISA or hardware model.
`FailureFixup` separately covers unhandled outcomes. No new axioms or
production imports are needed.

## Observed controls

Both modules checked in place and as scratch copies with sibling imports.
Scratch applications checked two-word requests with all loads mapped and
with the first load faulting (remainder two). Each independent scratch
mutation below failed type checking at the listed declaration.

| Change | Rejected at |
| --- | --- |
| Advance the `StepUC` store address by one | `uc_frame` |
| Require zero instead of the source word in `CopiedUC` | `uc_copied` |
| Require zero instead of the old value in `FrameUC` | `uc_frame` |
| Drop the successor from the `ShortUC` remainder equation | `uc_progress` |
| Increment the remainder in the `MinusUC` cancellation rule | `uc_minus` |
| Use landing PC 1 in the `uc_fixup` handler binder | `uc_fixup` |
| Require remainder one in `FullUC` | `uc_contract` |
