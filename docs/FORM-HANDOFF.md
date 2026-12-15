# From checked publication to the next generation

Run `./form --check FormLang/HandoffReboot.form`. The entry point is `handoff_reboot`. It combines [ELF construction](FORM-ELF.md) with the checked file protocol, without assuming an output ELF, an honest candidate, or a successful rename.

## Applying the result

1. Provide the byte radix equality `EqN r h256`, `RvLowerA d src c` and the zero guard result `ElfSuccess r (rvLength c)`. The guard supplies the capacity bound used by `handoff_reference`.
2. The continuation receives `boot`, `ref`, `ElfReference r boot`, `HandoffElf r d boot c ref` and `HandoffRun ref (HandoffElf r d boot c)`. This fixes the reference **before** the candidate or staging observations. Use `handoff_reference` directly with the capacity bound if the bidirectional `HandoffPublish` specification is needed.
3. Instantiate the run with availability, candidate bytes, metadata `m`, written count, capacity, temporary bytes and rename proposition. Supply `HRecorded m` and the observed `HEffect (HChecked ...) prior tmp ok out`. `HRecorded` describes inspected slots and natural identifiers, not successful checks. `HEffect` models installing the temporary bytes on success and leaving the prior file on failure.

`handoff_run` derives `HandoffOutcome` indexed by that status and output:

- **True:** `HPinned` holds. Availability, candidate equality to the pin, valid staging, temporary equality to the pin and rename all hold. Staging includes I/O, mode, descriptor and sibling identity, unchanged destination observation, exact counts and sufficient capacity. The output must be present. Its bytes `bs` satisfy `HandoffMatch`: both candidate and temporary bytes equal `bs`, and `HandoffElf` gives the layout, byte reload, fetch graph and terminal for `bs` itself.
- **False:** the pin conjunction is refuted and `HFileEq prior out` holds, including an absent prior file. No reload or generation claim is made about a preexisting destination. For the converse use `handoff_failure` with `HandoffPublish`.

## What transfers

On success choose any `Gen : HBytes -> Prop`, for example a machine-generation predicate at a fixed counter. Provide `HEq emitted ref` and `Gen emitted`. The result gives **both** `HEq bs emitted` and `Gen bs` for the same bytes that reload. For a theorem already about the reference, take `emitted = ref` and `hRefl ref`. Neither premise is needed for the reload or failure result.

The caller still owes any correspondence to a real compiler emission, machine execution, and actual host observations and effects. Equality to a pin does not prove provenance, real filesystem atomicity, physical boot or another successful generation.

A copied import closure passed `./form --check`. Five independent substitutions failed type checking: pinning the candidate to itself, checking candidate bytes instead of temporary bytes, assuming rename, replacing the emitted-to-reference equality with reflexivity, and replacing the preserved destination with absence.
