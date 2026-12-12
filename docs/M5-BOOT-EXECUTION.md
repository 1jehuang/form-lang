# M5 executable compiled boot histories

## Delivered scope

`FormLang/Architecture/BootExecution.lean` adds an operational call-boundary
boot driver, rather than another record of setup and dispatch assumptions.

* `evaluate_sound` proves that the fixed-fuel interpreter actually returns a
  source `Eval` of the production-selected `BootDispatch.dispatch`.
* `evaluate_compiled` turns that same computed output and cost into a concrete
  `Isa.Steps` run of `compile (gen dispatch)`. The output state is not chosen
  independently from the execution witness. `compiled_agrees` additionally
  proves that every supplied completed run of that compiled code has exactly
  the driver's computed state and cost.
* `setup` supplies the current/peer word indices, resume token, and result word
  index. `setup_abi` establishes all four argument equalities. `setup_memory`
  preserves **all** words, not only live jobs' slots.
* `frame` reads the actual returned result word and decodes its job token for
  the next call. It does not alternate a predetermined event list.
* `execution` constructs `BootProgress.Execution length` from initialized job
  slots and an `Active` finite prefix. It derives caller enabledness, compiled
  calls, setup preservation, and following the returned token. These are no
  longer separate premises supplied to the finite-history constructor.
* `peer_preserved` applies whether the peer is live or already retired.
  `retired_stays_retired` proves no resurrection across any later input in the
  active finite prefix. The constructed execution inherits bounded waiting
  and terminal equivalence from `BootProgress.Execution`.

`Active` says only that a further call is not made after a zero result. It
allows the final call to return zero and retire the last job. The driver is a
mathematically total function, but prefixes extending past zero are expressly
not certified. Retirement decisions remain the supplied `keep` schedule.

## Regression

Run from the repository root with the Lean toolchain on `PATH`:

```sh
lake build FormLang.Architecture.BootExecution
lake env lean scripts/BootExecution.lean
```

The four-call regression follows callers `false, true, false, false` and actual
returned tokens `token true, token false, token false, 0`. The middle retirement
means the last two calls select the same surviving job. Checks cover concrete
compiled runs, safe outputs, preservation of the retired peer, final retirement
of both jobs, preservation of unrelated memory and registers during setup,
rejection of the wrong first returned token, and rejection of a fifth call
after termination. The script audits the construction's transitive axioms,
allowing only Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.
Both commands passed on 2026-12-12. Existing warnings in imported `Sys.Exec`
and `BootProgress` are unchanged. The new module and regression have no warnings.

## Explicit remaining boundary

This is executable **Sys/abstract-ISA compiled call** linkage. It is not a
whole-ELF x86 execution theorem. In particular it does not prove that `boot.S`
executes the modeled register setup, shifts byte pointers correctly, preserves
memory through interrupt/service entry, follows the returned word at its actual
branch instructions, or reaches the selected dispatcher from the actual image.
It does not model CR3 switches, paging, instruction fetch, stack/RET discipline,
user interrupt frames, firmware initialization, or an infinite fair schedule.
The paired-image byte checker and separate x64 dispatcher proofs do not remove
these boot-assembly obligations. No M5 end-to-end completion claim follows.

The new files depend on the existing `BootProgress` and `BootPair` interfaces.
They do not modify those files or other concurrent lanes' work.
