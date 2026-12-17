import FormLang.Architecture.ServiceResidentTransferDefs
import FormLang.Architecture.ServiceResidentIssueCost

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

def extra : Admission.Decision → Nat
  | .run q => ServiceResidentStage.cost q.code.length
  | _ => 0

def elapsed (x : XSt) (e : Sys.KResident.Entry) :=
  Issue.elapsed x e + extra (Issue.choice x e)

/-- Dispatch through callee entry on run, otherwise issue alone, in the fixed
64-bit resident instruction projection. -/
theorem charge {x e y w} (a : Issue.Execution x e y w)
    (small : ∀ q, Issue.choice x e = .run q → q.code.length ≤ 256) :
    34 ≤ elapsed x e ∧ elapsed x e ≤ 1420 ∧
    (elapsed x e = 1420 ↔ ∃ q, Issue.choice x e = .run q ∧ q.code.length = 256) ∧
    (∀ q, Issue.choice x e = .run q → elapsed x e = 127 + ServiceResidentStage.cost q.code.length) ∧
    ((¬∃ q, Issue.choice x e = .run q) → elapsed x e = Issue.elapsed x e ∧ elapsed x e < 127) := by
  obtain ⟨lo, hi, full⟩ := Issue.duration a
  unfold elapsed
  cases h : Issue.choice x e with
  | run q =>
    have bound := small q h
    have price := full.mpr ⟨q, h⟩
    simp [extra, price]
    unfold ServiceResidentStage.cost copyCost
    split <;> omega
  | reject | cancel =>
    simp [h] at full
    simp [extra] <;> omega

#print axioms charge

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
