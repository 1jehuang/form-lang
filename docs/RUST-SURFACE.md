# Rust contracts

`scripts/form-rust.py` accepts a Rust library root (rustc, edition 2024) or a
text MIR artifact from an existing compiler invocation. It does not parse a
Rust dialect. Use a trusted compiler and trusted Lean contract. For Cargo
projects use the artifact emitted with the relevant dependencies and cfgs.

```sh
lake build FormLang.Refine
scripts/form-rust.py path/to/policy.mir --function owns_session --contract policy.lean.in
```

The Lean file contains one `-- FORM_RUST_DEFS` line. Each selected function
becomes a definition with its original name, positional String arguments and
Bool or List String output. Write the theorem independently of the definition.
The driver checks the resulting module with warnings as errors. It is not a
certificate verifier for arbitrary contracts: review the theorem statements,
proofs and their printed axioms. The Jcode acceptance suite is
`verification/hosted/check-form.sh` in the Jcode repository.

## Trust boundary

The claim is about normal return values of the generated Lean definitions.
Text MIR is unstable. Compiler, artifact provenance, parser and symbolic
translation are trusted, not kernel verified. The symbolic executor understands
acyclic string policies with shared references to inputs, equality, boolean
branches, literal components, owned string copies and aggregate returns. It
assumes valid immutable inputs, standard string equality and faithful successful
copies. Arrays and tuples are represented by ordered lists. Unwind, cleanup,
resource exhaustion, timing, other crate items and the resulting executable
are not verified. Select functions explicitly. Unsupported instructions on
selected normal paths fail the run, not a proof of the rest of the crate.

`FormLang/Experiments/RustClosure.lean` states the separate graph coverage
obligation for invariant transfer, with a counterexample when coverage fails.
It does not establish that rustc or the bridge meets that obligation. A second
compiler including jr-rust would need a semantic adapter and its own evidence,
not a reinterpretation of an accounting trace as MIR.
