import FormLang.Architecture.KernelLeaf
import FormLang.Sys.Encode

/-! Bind a verified kernel leaf to the actual emitted ISA words. Keep the
serialization library out of native clients that only need the leaf contracts. -/
namespace FormLang.Architecture.KernelLeaf
open Isa

/-- Decoding alone does not enforce canonical padding. Require reassembly,
termination under the precondition, and the postcondition on *every* run. -/
def Leaf.Checked (leaf : Leaf) (words : List Nat) : Prop :=
  ∃ prog, decodeAll words = some prog ∧ assemble prog = words ∧ prog = compile leaf.witness ∧
    ∀ s, leaf.pre s → (∃ t c, Steps prog 0 s prog.length t c) ∧
      ∀ t c, Steps prog 0 s prog.length t c → leaf.post s t c

theorem Leaf.check (leaf : Leaf) (words : List Nat)
    (same : assemble (compile leaf.witness) = words) : leaf.Checked words := by
  subst words
  refine ⟨_, decode_assemble _, rfl, rfl, ?_⟩
  intro s h
  obtain ⟨u, cost, ev, post⟩ := leaf.total s h
  refine ⟨⟨u, cost, compile_run ev⟩, ?_⟩
  intro t c run
  obtain ⟨rfl, rfl⟩ := machine_eq_source ev run
  exact post

end FormLang.Architecture.KernelLeaf
