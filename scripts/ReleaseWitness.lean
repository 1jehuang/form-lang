import Lean
import FormLang.Experiments.RuntimeReleaseDemo

/-! Independent reference for the *one* registered profile. Check the
complete acceptance set, not just agreement on two test candidates. -/
namespace FormReleaseWitness
open FormLang.Runtime FormLang.Experiments.RuntimeReleaseDemo

set_option autoImplicit false

theorem literal : Released releasePolicy ([1, 0] : List UInt8) :=
  @_root_.FormLang.Experiments.RuntimeReleaseDemo.fullCert

theorem exactAdmission (bytes : Artifact) :
    Released releasePolicy bytes ↔ bytes = [1, 0] := by
  constructor
  · intro h
    let w : Input → Nat := fun _ => 0
    have copies : Copies bytes := (h.correct w trivial).1
    cases copies with
    | viaFirst => rfl
    | viaSecond =>
      have faster : 4 ≤ 2 := h.runtime rfl w trivial Input.short first (literal.correct w trivial)
      exact False.elim ((by decide : ¬ 4 ≤ 2) faster)
  · rintro rfl
    exact literal

open Lean in
run_meta do
  let info ← getConstInfo ``literal
  unless (info.value? (allowOpaque := true)).any (fun e => e.consumeMData.isConstOf ``fullCert) do
    throwError "certificate is not exactly the named proof"
  for n in #[``literal, ``releasePolicy, ``fullCert, ``exactAdmission] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
  IO.println "FormReleaseWitness: exact admission and axioms checked"

end FormReleaseWitness
