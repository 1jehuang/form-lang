import FormLang.Sys.Encode
import FormLang.Design

/-!
# Self-hosting: what a form-lang compiler written in form-lang must prove

Stage 0 is `compile`, written and proven in Lean. Stage 1 is a compiler written
as a form-lang program `p : Stmt`: it reads a serialized source program from
memory at `IN` and writes the machine image to memory at `OUT`.

* `CompilerSpec p`: on every input program, `p` terminates and leaves exactly
  stage 0's image `assemble (compile s)` at `OUT`. This is the single theorem a
  self-hosted compiler has to discharge.
* `self_hosted_correct`: given it, the image stage 1 produces runs the input
  program with exactly its source state and cost (all of `compile_correct` and
  `source_to_binary` transfer, nothing re-proven).
* `self_hosted_optimal`: optimality proven at the source level still holds for
  stage 1's output.
* `bootstrap_fixpoint`: stage 1 compiling its own source yields byte-for-byte
  the image stage 0 produced for it. The bootstrap check is a theorem.
* `self_hosted_cost`: stage 1's own running time (compile time) is an `Eval`
  cost like any other, so build cost is provable too.
-/

set_option linter.deprecated false

namespace FormLang.SelfHost
open Isa

/-- Serialization of source programs (prefix code, tag first). -/
def ser : Stmt → List Nat
  | .basic b => 0 :: encode (.basic b)
  | .seq s t => 1 :: ser s ++ ser t
  | .ifz r s t => 2 :: r :: ser s ++ ser t
  | .whilenz r s => 3 :: r :: ser s
  | .asm D => 4 :: D.length :: assemble D

/-- `xs` sits at address `a` of memory `m`. -/
def At (m : Nat → Nat) (a : Nat) (xs : List Nat) : Prop := ∀ i (h : i < xs.length), m (a + i) = xs[i]

def IN : Nat := 0x100000
def OUT : Nat := 0x200000

/-- **The self-hosting obligation.** -/
def CompilerSpec (p : Stmt) : Prop :=
  ∀ s st, At st.mem IN (ser s) →
    ∃ st' c, Eval p st st' c ∧ At st'.mem OUT (assemble (compile s))

/-- **Self-hosted compilation is correct, exactly.** Whatever stage 1 outputs,
loaded and executed, runs every source program with the same final state and
exactly the same cost vector. -/
theorem self_hosted_correct {p : Stmt} (hp : CompilerSpec p) (s : Stmt) (st : MSt)
    (hin : At st.mem IN (ser s)) :
    ∃ stc cc, Eval p st stc cc ∧ At stc.mem OUT (assemble (compile s)) ∧
      ∀ {r r' : MSt} {c : Cost Res}, Eval s r r' c →
        StepsF (fetchW (loadImg r.mem OUT (assemble (compile s))) OUT (compile s).length)
          0 r (compile s).length r' c := by
  obtain ⟨st', c, he, hout⟩ := hp s st hin
  exact ⟨st', c, he, hout, fun h => source_to_binary h OUT⟩

/-- **Optimality survives self-hosting.** -/
theorem self_hosted_optimal {p : Stmt} (_hp : CompilerSpec p) {spec : MSt → MSt → Prop}
    {s : Stmt} (h : SOptimal spec s) : MOptimal spec (compile s) :=
  optimal_on_isa h

/-- **Bootstrap fixed point.** Stage 1 applied to its own source writes exactly
the image stage 0 built for it. -/
theorem bootstrap_fixpoint {p : Stmt} (hp : CompilerSpec p) (st : MSt) (hin : At st.mem IN (ser p)) :
    ∃ st' c, Eval p st st' c ∧ At st'.mem OUT (assemble (compile p)) :=
  hp p st hin

/-- Stage 1's own cost (compile time) is deterministic and exact: two runs on
the same input cost exactly the same. -/
theorem self_hosted_cost {p : Stmt} {st st1 st2 : MSt} {c1 c2 : Cost Res}
    (h1 : Eval p st st1 c1) (h2 : Eval p st st2 c2) : c1 = c2 :=
  (Eval.det h1 h2).2

end FormLang.SelfHost
