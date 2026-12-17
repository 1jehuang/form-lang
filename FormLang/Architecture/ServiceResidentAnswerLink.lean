import FormLang.Architecture.ServiceResidentAnswerPublication
import FormLang.Architecture.ServiceResidentAnswerRate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

/-- Paid service returns to the pair check in the fixed 64-bit resident projection. -/
theorem paid {ram f nonce n s t fs x e y w b j}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j) {q} (eq : Issue.choice x e = .run q) :
    entry e.response b = ⟨0x11ea01,b⟩ ∧ (delay e.response = 6 ∨ delay e.response = 9) := by
  have service := d.service
  rw [eq] at service
  generalize e.response = response at service ⊢
  cases service
  rw [Guest.Low.Wrapper.response]
  split
  · exact ⟨rfl, Or.inr rfl⟩
  · exact ⟨rfl, Or.inl rfl⟩

/-- A bypass ends at the answer entry of the supplied transfer receipt. -/
theorem skipped {ram f nonce n s t fs x e z y w b j dst}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (r : Transfer.Receipt ram (f n) x e z y w b j dst)
    (no : ¬∃ q, Issue.choice x e = .run q) :
    entry e.response b = dst ∧ j = 0 ∧ delay e.response = 0 := by
  have service := d.service
  rw [(r.skipped no).1]
  generalize e.response = response at service ⊢
  cases eq : Issue.choice x e with
  | run q => exact (no ⟨q,eq⟩).elim
  | reject | cancel =>
    rw [eq] at service
    cases service
    exact ⟨rfl,rfl,rfl⟩

#print axioms paid
#print axioms skipped

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
