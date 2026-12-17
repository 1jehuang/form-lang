import FormLang.Architecture.ServiceResidentRefillView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (Header Batch Entry)
open Sys.KReady.Progress (Call Round)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Sys.KService.Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {z : Done.State} {ie : Bool} {irq : Mask.Supply}

theorem replay (p : Submit.Trail u w j s y) (origin : XSt) (ie : Bool)
    (u' w' : Status) (g : Mask.Supply)
    (rd : ∀ a, s.reads ≤ a → a < y.reads → u' a = u a)
    (rx : ∀ a, s.rx ≤ a → a < y.rx → w' a = w a) :
    Relay.cpu origin ie u' w' g j (.active s) = some (.active y) := by
  induction j generalizing s with
  | zero => rw [Relay.cpu, show s = y from p]
  | succ j ih =>
    obtain ⟨access, t, step, rest⟩ := p
    have one : Submit.Trail u w 1 s t := ⟨access, t, step, rfl⟩
    obtain ⟨lo, first, _, changeTape⟩ := Submit.run_effect one.run
    obtain ⟨hi, last, _, _⟩ := Submit.run_effect rest.run
    have same := changeTape u' w'
      (fun a l r => rd a l (Nat.lt_of_lt_of_le r hi))
      (fun a l r => rx a l (Nat.lt_of_lt_of_le r last))
    have next : Submit.step u' w' s = some t := by
      rw [Submit.run] at same
      cases e : Submit.step u' w' s <;> rw [e] at same <;> exact same
    rw [Relay.cpu, Relay.packet_step access, next]
    exact ih rest (fun a l => rd a (Nat.le_trans lo l))
      (fun a l => rx a (Nat.le_trans first l))

#print axioms replay

end FormLang.Architecture.ServiceResidentWitnessElf.Refill
