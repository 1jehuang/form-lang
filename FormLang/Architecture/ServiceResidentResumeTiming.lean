import FormLang.Architecture.ServiceResidentResumeObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

/-- First controller terminal, excluding any guest execution or resumption. -/
theorem Flight.time {ram origin ie u w irq dev x e a io p m}
    (g : Flight ram origin ie u w irq dev x e a io p m) (k : Nat) :
    (∃ t, drive origin ie u w irq k p = some t ∧ Final t) ↔
      ((¬∃ q, Issue.choice x e = .run q) ∧ k = m+681) ∨
      ∃ q, Issue.choice x e = .run q ∧ k = m+ServiceResidentStage.cost q.code.length := by
  cases g with
  | bypass no _ _ _ endAt =>
    rw [(exact_time endAt (Or.inr rfl) k).2.1]
    refine ⟨fun h => .inl ⟨no,h⟩, ?_⟩
    rintro (⟨_,h⟩ | ⟨q,eq,_⟩)
    · exact h
    · exact False.elim (no ⟨q,eq⟩)
  | invoke g _ endAt _ _ =>
    rw [(exact_time endAt (Or.inl g.entry) k).2.1]
    simp [g.paid]

#print axioms Flight.time

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
