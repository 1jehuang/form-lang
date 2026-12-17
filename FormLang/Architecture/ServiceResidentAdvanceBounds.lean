import FormLang.Architecture.ServiceResidentAdvanceVisit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z}

theorem Visit.bounds (r : Visit ram origin f nonce st d j ops x e c gs a v bank fs t n z) :
    59 ≤ ticks c gs ∧ ticks c gs ≤ 286 ∧ (gs ≠ [] → ticks c gs ≤ 283) := by
  cases gs with
  | nil => simp [ticks]
  | cons g gs =>
    obtain ⟨_, pass, _⟩ := r.scheduled
    obtain ⟨_, _, lo, hi, _⟩ := pass.position
    rw [ticks]
    omega

theorem Cycle.bounds (h : Cycle r u w k b) :
    832 ≤ k ∧ k ≤ 416020912 ∧
    (∀ s q, b = .scan s q → 773 + ticks c gs ≤ k ∧ k ≤ 416000384 + ticks c gs) ∧
    (∀ q, b = .wire q → 20542 ≤ k ∧ k ≤ 416020912) := by
  cases h with
  | accepted ex _ _ =>
    obtain ⟨lo, hi⟩ := ex.bounds.2.2.1 _ rfl
    obtain ⟨minTicks, maxTicks, _⟩ := r.bounds
    exact ⟨by omega, by omega, fun _ _ _ => ⟨Nat.add_le_add_right lo _,
      Nat.add_le_add_right hi _⟩, fun _ eq => by cases eq⟩
  | refused ex =>
    obtain ⟨lo, hi⟩ := ex.bounds.2.2.2 _ rfl
    exact ⟨by omega, hi, fun _ _ eq => (by cases eq), fun _ _ => ⟨lo, hi⟩⟩

#print axioms Visit.bounds
#print axioms Cycle.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
