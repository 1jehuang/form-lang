# Contributing to FormLang

## Try a small proof

From the root of a trusted checkout on Linux x86-64, run:

```sh
./form --version
./form --check examples/image.form
```

Open [image.form](examples/image.form). The `sum` theorem checks the result,
while `exact_row` checks the instruction. Try swapping the operands in a copy
and running `--check` on it. The sum still holds, but `exact_row` should fail.
See the [language guide](docs/FORM-LANGUAGE.md) for syntax and the
[proof guide](docs/FORM-MATH.md) for more examples.

## Choose checks for your change

- **Form source or documentation:** Run `./form --check` on the changed
  examples and on programs that use any definitions you changed.
- **Compiler:** Follow the [host guide](docs/FORM-HOST.md) to rebuild
  the compiler. Test with the rebuilt compiler, not just the bundled `./form`.
  For a checker fix, include a valid input and a nearby invalid one. Check
  that the latter fails for the intended reason.
- **Lean reference proofs:** Follow the [Lean setup](docs/LEAN-REFERENCE.md).
  Once imports are built, run `scripts/check-proof.py FILE.lean` with the
  path to each changed proof. Keep the claim intact rather than adding an
  axiom or using `sorry`.

## Open a pull request

Keep the change focused. Describe the problem, the expected behavior and
what changed. Include a small reproducer for a bug, the commands you ran,
the results and any checks you skipped.

Call out changes to syntax, public interfaces or trusted assumptions. For a
proof, state what it guarantees and under which preconditions. For a timing
measurement, give the hardware and workload. Distinguish measurements from
proved bounds and say what remains open.

See the [FormLang Community License](LICENSE) for the project terms.
