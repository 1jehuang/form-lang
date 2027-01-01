# Contributing to FormLang

## Try a small proof

From the root of a trusted checkout on Linux x86-64, run:

```sh
./form --version
./form --check examples/add.form
./form --check --kind rows examples/image.form
```

[add.form](examples/add.form) names a contract for the entire program.
[image.form](examples/image.form) illustrates narrower component proofs.
The `sum` theorem checks the result, while `exact_row` checks the instruction.
Try swapping the operands in a copy of `image.form` and running `--check
--kind rows` on it. The sum still holds, but `exact_row` should fail.
See the [language guide](docs/FORM-LANGUAGE.md) for syntax and the
[proof guide](docs/FORM-MATH.md) for more examples.

## Choose checks for your change

- **Form source or documentation:** Run `./form --check` on the changed
  examples and on programs that use any definitions you changed. Use
  `--check --kind rows` for intermediate component examples only.
- **Compiler:** Follow the [host guide](docs/FORM-HOST.md) to rebuild
  the compiler. Test with the rebuilt compiler, not just the bundled `./form`.
  For a checker fix, include a valid input and a nearby invalid one. Check
  that the latter fails for the intended reason.
- **Execution model:** Run `python3 -B scripts/test-model.py` for image and
  assembly readback, `python3 -B scripts/test-prefix.py` for semantics and
  refusal controls, and `python3 -B scripts/kernel/test_model.py` for linked
  byte witnesses. The [release suite](scripts/check-release.sh) also checks
  the pinned [model inventory](FormLang/ModelIndex.form). Review changes to
  the imported proofs and adapters before changing pins or rebuilding.
- **Work reports:** Run `python3 -B scripts/test-work.py` and
  `python3 -B scripts/kernel/test_work.py`. Exercise both a repriced body
  and a stale claim on the same binary. Distinguish static counts from
  timing, and a finite-path bound from termination.
- **Kernel:** Build with `scripts/kernel/build.sh form-kernel` in this
  checkout. It uses the pinned `./form`, not an installed compiler. See
  [the linked checks](docs/MACHINE-PROOFS.md#linked-work-evidence).
- **Proofs:** Use Form. The [Lean reference](docs/LEAN-REFERENCE.md) is
  frozen; do not add or edit Lean proofs. Keep the claim intact, link it to
  the implementation and require a meaningful failure after a mutation.
  Run `python3 -B scripts/check-lean-frozen.py`. Keep isolated experiments
  out of the shipped proof library and production imports.

## Release notes

For a Form kit or Form Kernel release, follow the [announcement guide](docs/DISCORD-RELEASE.md).
The same GitHub notes feed Discord and the [updates page](https://jcode.sh/form-lang/updates).
Ordinary commits appear only on the site.

## Open a pull request

Keep the change focused. Describe the problem, the expected behavior and
what changed. Include a small reproducer for a bug, the commands you ran,
the results and any checks you skipped.

Call out changes to syntax, public interfaces or trusted assumptions. For a
proof, state what it guarantees and under which preconditions. For a timing
measurement, give the hardware and workload. Distinguish measurements from
proved bounds and say what remains open.

See the [FormLang Community License](LICENSE) for the project terms.
