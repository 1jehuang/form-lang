# M6: two-job boot dispatch

Import `FormLang.Architecture.BootDispatch`. The M2 binding and the normal
`scripts/formboot/Dispatch.lean` emitter use the same `Sys Unit` value:

```lean
open FormLang FormLang.Isa FormLang.Sys
#check Backend.X64.object "form_dispatch" (compile (gen Architecture.BootDispatch.dispatch))
```

The object expression also needs `import FormLang.Backend.X64`. Arguments 0
through 3 remain the current slot word index, peer slot word index, opaque
resume token (zero retires), and result word index. The dispatcher saves the
token, then writes the nonzero peer token or falls back to the resume token.
If both are zero, the result is zero. Neither candidate dereferences a token.

## Selection and proof boundary

`BootDispatch.family` uses the M5 identity view. Safety requires distinct
current and peer slots and is preserved by keeping both argument registers
unchanged. The action labels whether the peer is empty. It is enabled exactly
when it describes the input memory, and **does not specialize the code**.
Both plans implement the same ordered memory updates (`footprint`), including
when the result aliases a slot. `family.compiled` transfers the evaluation
and price to ISA steps via M5 refinement. `dispatch_exact` specializes this
to the selected code and derives the action from memory.

Exact Form ISA costs in order (instructions, loads, stores, branches, flushes):

| Plan | Empty peer | Live peer |
| --- | --- | --- |
| Reload chosen slot | (5, 2, 2, 1, 0) | (6, 2, 2, 2, 0) |
| Forward live register | (4, 1, 2, 1, 0) | (5, 1, 2, 2, 0) |

The live-peer path pays an extra jump. `unique` proves each synthesis frontier
contains only forwarding. `selected` takes the head of their intersection,
proved nonempty. `dominates` proves strict Pareto improvement over reload in
both cases. Only the selected generator reaches the object emitter. This is a
comparison of two plans, not a global lower bound or an x86 timing claim.

## Reproduce

Build the new import explicitly before running the unchanged boot gate, which
only builds its original dependencies:

```sh
lake build FormLang.Architecture.BootDispatch
scripts/formboot/test.sh
```

The gate exercises the linked x86 object in QEMU, including spinner retirement
and six negative controls. The emitted `form_dispatch` object compared
byte-for-byte equal to the prior dispatcher with the same toolchain.
