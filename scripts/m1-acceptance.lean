import Lean
import FormLang.Stage2.Bootstrap

/-! M1 #8: execute an already emitted compiler image on arbitrary inputs.
The instruction store is independent of the input state. No self-input or
nonempty-output hypothesis is needed. Run after `lake exe bootstrap ...`. -/
namespace FormLang.M1Acceptance
open Isa SelfHost SelfHost.Stage1 Front Stage2

private theorem runImage {p : Stmt} {code : Nat → Nat}
    (hc : At code OUT (assemble (compile p))) {st out : MSt} {cost : Cost Res}
    (ev : Eval p st out cost) :
    StepsF (fetchW code OUT (compile p).length) 0 st (compile p).length out cost := by
  refine StepsF.of_steps ?_ (compile_run ev)
  intro pc
  have loaded : ∀ {base : Nat} {xs : List Nat}, At code base xs → loadImg code base xs = code := by
    intro base xs hx
    funext a
    unfold loadImg
    split
    · next ha =>
        have hi : a - base < xs.length := by omega
        rw [getElem!_pos xs _ hi]
        simpa only [Nat.add_sub_of_le ha.1] using (hx _ hi).symm
    · rfl
  simpa only [loaded hc] using fetchW_load code OUT (compile p) pc

theorem stage1Image {code : Nat → Nat} (hc : At code OUT (assemble (compile stage1)))
    (s : Stmt) (st : MSt) (hin : At st.mem IN (ser s)) :
    ∃ out cost, StepsF (fetchW code OUT (compile stage1).length)
      0 st (compile stage1).length out cost ∧
      At out.mem OUT (assemble (compile s)) ∧
      out.regs 9 = OUT + (assemble (compile s)).length := by
  obtain ⟨out, cost, ev, post⟩ := stage1_with_length s st hin
  exact ⟨out, cost, runImage hc ev, post⟩

theorem pipelineImage {code : Nat → Nat} (hc : At code OUT (assemble (compile pipeline)))
    (cs : List Nat) (s : Stmt) (hp : parse cs = some s) (hz : ∀ c ∈ cs, c ≠ 0)
    (st : MSt) (hin : At st.mem TXT (cs ++ [0])) (hlen : TXT + cs.length < IN) :
    ∃ out cost, StepsF (fetchW code OUT (compile pipeline).length)
      0 st (compile pipeline).length out cost ∧
      At out.mem OUT (assemble (compile s)) ∧
      out.mem LENW = OUT + (assemble (compile s)).length := by
  obtain ⟨out, cost, ev, post⟩ := pipeline_with_length cs s hp hz st hin hlen
  exact ⟨out, cost, runImage hc ev, post⟩

-- A valid source can report precisely OUT, not strictly more than OUT.
theorem emptyAssembly : parseString "A 0\n" = some (.asm []) ∧
    assemble (compile (.asm [])) = [] := by constructor <;> rfl

open Lean in
run_meta do
  for n in #[``stage1Image, ``pipelineImage, ``emptyAssembly] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"M1 acceptance: {n}: {axs}"

end FormLang.M1Acceptance
