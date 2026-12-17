import FormLang.Architecture.ServiceResidentTransferFetch
import FormLang.Architecture.ServiceResidentIssueChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
/-- A single instruction clock from the first guard after scheduler RET.
Rejections and cancellation end on the response path. A paid admission
continues through the argument copy and stops on the guest entry itself. -/
def exit (pc : Nat) := pc = 0x10040f ∨ pc = 0x11e80a

instance (pc : Nat) : Decidable (exit pc) := by unfold exit; infer_instance

def advance (s : S) : Option S :=
  if exit s.pc then none
  else if 0x11e6cb ≤ s.pc ∧ s.pc < 0x11e713 then step s
  else Issue.advance s

def drive : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (advance s).bind (drive n)

theorem drive_add (n k : Nat) (s : S) : drive (n+k) s = (drive n s).bind (drive k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,drive]; rfl
  | succ n ih =>
    rw [Nat.succ_add,drive,drive]
    cases advance s with
    | none => rfl
    | some t => exact ih t

theorem location {m pc op fall} (f : fetch m pc = some (op,fall)) :
    0x11e6cb ≤ pc ∧ pc < 0x11e713 := by
  unfold fetch at f
  split at f
  · next low =>
    refine ⟨low,?_⟩
    apply Nat.lt_of_not_ge
    intro h
    have cut : 0x11e713 - pc = 0 := by omega
    rw [cut, Nat.min_zero] at f
    change none = some (op,fall) at f
    contradiction
  · contradiction

#print axioms drive_add
#print axioms location

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
