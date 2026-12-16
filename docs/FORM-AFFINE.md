# Native affine proof boundary

`FormLang/ModAffineFrame.form` proves the **modulo 2^64** contract by
term. `ma_sound` covers LI/ADD programs and literal/input sums, and
`ma_accepted` adds the structured frame and length checks. Passing the
origin and all 27 unit comparisons implies that on every generated bank
both simulated word reads have the **same unique bounded result**.
Every exact output read is also congruent to the unbounded RHS. Neither
the probes nor any other execution have a sum-fit precondition.
Conversely, `ma_complete` constructs passing comparisons from common
unique results on all banks. These are theorems about the relations
below, not about a parser, executable exit code or hardware.

`FormLang/AffineFrame.form` proves two implications by term, without
invoking `by affine` or importing a Lean result:

* `af_exact`: for **any** derivations of the instruction and term grammars,
  any legal output register, and exact comparisons passing at zero and one
  unit per coordinate, the final register has the RHS as its unique value
  on **every** initial bank of generated naturals. Neither sampled nor
  arbitrary sums are bounded in this theorem.
* `af_accepted`: the same conclusion from `AfAccepted`, a structured
  verifier-frame relation. Here **all intermediate sums at the probes must
  fit** in unsigned 64 bits. This is a precondition for interpreting the
  executable's answer as an exact check, not a claim about how the host
  handles overflow. The conclusion remains about exact arithmetic.

`AfExact w g` means `ResultW (w x) (g x)` for every `AfNat x`: there is a
read of `g x`, and every read agrees with it in `EqN`. Only coordinates
0 through 26 have to be generated `Count`s. No function extensionality,
new primitive, axiom, or induction over arbitrary Church encodings is used.

## What connects the probes to execution

* `Affine` and `AffineBasis` import the arithmetic and ISA library via
  `SysDecimal`. Constants, projections and addition preserve
  `f(0) + f(z) = f(x) + f(y)` whenever `x+y` equals `z` on the 27
  coordinates. If `f` and `g` agree at zero, cancellation of that common
  intercept makes agreement closed under addition. `af_prefix` builds
  the desired bank one coordinate at a time, adding `x[k]` copies of the
  kth **actual witness** to the prefix. `af_finish` transports agreement
  at the full prefix to `x` by adding zero. `af_basis` takes an explicit
  `IsCount af27` for symbolic induction. `af_nat27` proves it independently
  and `af_width` obtains it directly from the output bound in both clients.
* `AffineExec` starts with `bank x` and unused zero memory. For every
  in-range register, `AfInv` supplies one affine function with exact graph
  reads for every input. `af_li` and `af_addI` preserve it through the
  library's `execB`, `setReg`, `updW` and `bindW`, including both reads
  from the old bank on an aliased destination. No memory instruction occurs.
* `AffineGrammar` uses `SelfHostData.Words`, `recordW` and `encodeB`.
  `AfCode` appends only `li d v` = `[0,d,v,0]` or `addI d a b` =
  `[1,d,a,b]` and executes that very step. `AfTerms` starts at zero,
  appending `[0,v]` or `[1,i]` and adding a literal or an **initial** read.
  Each register is below 27. Each literal is generated and `SysWord`
  (strictly below the ISA power `2^64`). `afStoreSafe` records every
  post-write value, even if later overwritten. `afAccumSafe` records every
  partial RHS. Neither grammar assumes the affine invariant or equivalence.
* `AffineFrame` uses `[n,m,d] ++ image ++ terms`, the same image as the
  program derivation. `AfLimit` requires `1 <= n <= 2^17` and
  `1 <= m <= strippedBytes <= 2^17`. The image is `4*n` words (at most
  524288), and terms occupy `2*m`. `AfChecks` requires the origin and
  `AfPoints`, not merely a list of 28 possibly repeated tests. `af_le`
  handles the saturating and exact-difference cases of `subW`. Two zero
  differences give equality by antisymmetry. No unsigned underflow
  assumption is made about these comparisons. Data expressions contain
  addition only. The executable's loop decrements require nonzero guards.

## Wrapping on either side

* `ModAffine.MaEq m a b` witnesses generated `p,q` with
  `p*m + a = q*m + b`. `ma_pair` shuffles the sums, `ma_cancel`
  moves the common prefix past the multiples and cancels it, and
  `ma_trans` adds two agreements and cancels their shared middle.
  `ma_closed` aligns potentially **unequal** natural intercepts before
  cancellation. `ma_basis` reuses `af_span` on arbitrary generated
  coordinates. There is no reduction or induction bound on totals.
* `ModAffineWord` imports `IsaQuotient` and `AffineClient`. `ma_small`
  applies `divrem_unique` at the common translated total, so congruent
  bounded representatives coincide. `ma_reduce` gets a quotient and
  remainder from `divrem_exists` and a unique `modW` result from
  `mod_result`. `MaRep` includes existence, uniqueness, range and
  congruence. `ma_sum` proves that reducing the sum of two already
  reduced words represents the unbounded sum. No modular oracle is used.
* `ModAffineExec.MaInv` pairs `execB` with a second state initialized
  by reducing the generated input coordinates. LI writes its legal
  literal unchanged. `maAddI` reads both old registers, adds and reduces,
  then uses the same `setReg` update. `ma_addI` imposes no distinctness
  conditions. Memory remains unused. `ModAffineGrammar` indexes both
  runs by the same records. The RHS reduces zero, each initial read or
  literal, and each partial sum. `ma_cover_code` and `ma_cover_terms`
  supply such runs for **every** original `AfCode` and `AfTerms`
  derivation without requiring their fit histories to hold.
* `ModAffineFrame.MaTest` reads the reduced RHS and requires both
  saturating differences against the reduced program read to be zero.
  `ma_sample` uses `af_test` to recover equality and hence congruence.
  `ma_verify` applies `ma_basis` and returns `MaCorrect`. `MaAccepted`
  requires `PowTwo sys64 m` and preserves `afFrame`, `AfLimit`, register,
  literal and length restrictions. The modular result alone does not
  imply exact equality. The original exact theorems above are unchanged.

## Controls

Run `for f in FormLang/Affine*.form; do ./form --check "$f" || exit 1; done`.
All eight endpoints checked on the checkout host (SHA-256 prefix
`c52e3c6a`) and independently with the `0f6c24e:form` host verified against
`e64b4f83099ae1d15c814ab1e3629c57031d852477eeb257f4693c21b5048911`.

* `AffineUnits.af_exists` constructs one-hot banks by shifting the first
  one. `AffineClient.af_accept0` proves acceptance for `L 0 0` and the
  34-byte `theorem claim : out0 = 0 by affine`. Its exponent parameter is
  a generated count equal to 16 (`af_exponent` supplies it). The exponent
  and certificate eliminator `af_client` are kept separate to avoid
  normalizing a closed unary power or a fully expanded 27-step induction.
  `af_alias` independently proves the exact read for `P 0 0 0`.
* `AffineReject.af_omit_zero`, `af_omit_pass` and `af_omit_fail` prove
  that zero vs `inK` passes at zero and at every other unit, failing at
  K, for **any** legal K. `af_no_origin` constructs the actual 27-term
  list `in0 + ... + in26`, equal to 1 at every unit but not at zero.
  `af_one_way` shows why comparing just `0 - 1` fails to detect inequality.
* `af_bad_reg`, `af_empty_code`, `af_empty_terms`, `af_oversize_image`
  and `af_oversize_line` reject index 27, the two zero counts, 131073
  instructions and 131073 bytes. The last two use `PowTwo afBits cap`
  and test `succN cap`. `af_max`, `af_overflow` and `af_wrap_false` use
  `SysRadix.sys_threshold` (`10*q+6 = 2^64`): `10*q+5` is legal but
  adding 1 neither fits nor gives zero as a natural.

Observed `--check` controls on the pinned executable, not derivations
about host code. Each program was followed by one line
`theorem claim : <equality> by affine`. `MAX` denotes the decimal literal
`18446744073709551615`, and the ellipsis below expands to every input once.

| Program | Equality | Observed |
|---|---|---|
| `L 0 0` | `out0 = 0` | pass |
| `P 26 26 26` | `out26 = in26 + in26` | pass |
| `L 0 1` | `out0 = in0 + ... + in26` | failed theorem |
| `L 0 0` | `out0 = in26` | failed theorem |
| `L 0 0` or `L 0 1` | `out0 = 1` or `out0 = 0`, respectively | both failed |
| `L 0 0` | `out0 = in27` or `out0 = 18446744073709551616` | rejected register or literal |
| `M 0 0 0` | `out0 = 0` | rejected opcode |
| `S L 26 MAX S L 0 1 P 26 26 0` | `out26 = 0` | **pass** |
| `L 26 0` | `out26 = MAX + 1` | **pass** |

The last two are counterexamples to importing a bare executable verdict
as exact equality. Passing probes also cannot establish fit on arbitrary
inputs: `P 26 26 26` doubles `2^63` to `2^64`. For an exact interpretation
of an actual word execution, require word inputs and the program and
RHS range histories at that input too.

### Modular controls

Run `for f in FormLang/ModAffine*.form; do ./form --check "$f" || exit 1; done`.
All seven endpoints checked on the checkout host with SHA-256
`a626f37fe997c88a38aeeffb0d1de57549a7da412de7866d79600c03b353417c`.

* `ModAffineClient.ma_exists` uses `sys_threshold` (supply `sys_nat15`
  for its symbolic induction) to construct `MaBoundary m b`: the actual
  power, legal MAX and one, and `MAX+1 = m` as naturals. `ma_program`,
  `ma_clear`, `ma_term` and `ma_rhs` construct the encoded runs for the
  last two rows above. `ma_examples` proves **both** sets of passing
  probes from this arithmetic boundary. The positive clients use
  `af_points`, not an assumption that probes pass. They do not parse
  decimal text or construct byte-length certificates.
* `ModAffineReject.ma_mutation` proves that adding one more copy of any
  legal input to an affine function cannot pass: its unit would force
  zero congruent to one, even with an arbitrarily large common prefix.
  It uses `AfLiteral w1`, provided by `ma_lit1` at the same threshold.

Observed separately with the same host and two-line `--check` format as
above, using `theorem claim : out26 = <RHS> by affine`. Each positive
returned 0 (`checked claim by affine`), each mutation 1 (`theorem claim failed`).

| Program | Passing RHS | Failing RHS |
|---|---|---|
| `S L 26 MAX S L 0 1 P 26 26 0` | `0` | `in26` |
| `L 26 0` | `MAX + 1` | `MAX + 1 + in26` |
| `P 26 26 26` | `MAX + 1 + in26 + in26` | `MAX + 1 + in26` |
| `S L 0 MAX P 26 26 0` | `MAX + in26` | `MAX + in26 + in26` |

## Still outside the proof

Neither `AfAccepted` nor `MaAccepted` derives its premises from an
exit status. `bootstrap/affine_source.form` must recognize the stripped
ASCII declaration, token boundaries, decimal digit limits (20 literal,
two register, counting leading zeros), name and keyword rules, NUL,
alignment, tags and operands. `bootstrap/proofs.form` must validate the
published span, compare the original image, isolate and stage the frame.
The relation builds the frame structurally, not by replaying memory copies.

`bootstrap/affine.form` must clear both banks, visit 27 then 26 down to
0, read the right records, and latch any failure through publication.
Point 27 writes ones at scratch words 127 and 227, outside the two
27-word banks starting at 100 and 200. Only the register bound lets it
stand for zero. Actual pointer arithmetic, termination, the mapping from
these executions to the `AfChecks` witnesses, and ISA/RV64 correspondence
are not proved here. The modular simulation models reduction after each
addition, not the host's implementation of that operation. These files
change neither the runtime checker nor the audit or release policy.
