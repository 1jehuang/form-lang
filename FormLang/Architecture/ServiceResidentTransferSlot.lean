import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

theorem load {i q a} (h : Read i q a) (slot : i < 16) (small : q.code.length ≤ 256) :
    data i ≤ a ∧ a < data i + 268 ∧ a < 2^64 ∧
      ∀ j, i ≠ j → a < data j ∨ data j + 268 ≤ a := by
  have bounds : data i ≤ a ∧ a < data i + 268 := by
    rcases h with rfl | ⟨k, hk, rfl⟩ <;> omega
  unfold data at bounds ⊢
  refine ⟨bounds.1, bounds.2, by omega, ?_⟩
  intro j ne
  omega

theorem store {q a} (h : Write q a) :
    a % 8 = 0 ∧ 0x11af88 ≤ a ∧ a + 8 ≤ 0x11c100 ∧
      (a + 8 ≤ 0x11afc0 ∨ 0x11b900 ≤ a) := by
  rcases h with rfl | rfl | rfl | rfl | ⟨k, _, hk, rfl⟩ <;> omega

theorem apart {i q a} (h : Read i q a) : ¬ Write q (a - a % 8) := by
  intro w
  have upper := (store w).2.2.1
  unfold Read data at h
  rcases h with rfl | ⟨k, _, rfl⟩ <;> omega

#print axioms load
#print axioms store
#print axioms apart

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
