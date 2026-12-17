import FormLang.Architecture.ServiceResidentNotifyRow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)

theorem Finish.bounds {origin y count st d i r out k b}
    (q : Finish origin y count st d i r out k b) :
    173 ≤ k ∧ k ≤ 96020602 ∧ (∀ s, b = .send s → k ≤ 96000077) ∧
    (∀ ph, b = .shared ph → 20540 ≤ k) := by
  cases q with
  | sent p =>
    obtain ⟨_,lo,hi,_⟩ := (Notify.bound p.walk).1 rfl
    exact ⟨lo, by omega, fun _ _ => hi, fun _ eq => by cases eq⟩
  | refused p _ =>
    obtain ⟨_,lo,hi⟩ := (Notify.bound p.walk).2 rfl
    exact ⟨by omega, by omega, fun _ eq => (by cases eq), fun _ _ => by omega⟩

variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z}

theorem Cycle.bounds (q : Cycle r u w k b) :
    832 ≤ k ∧ k ≤ 512021272 ∧
    (∀ s, b = .send s → gs = [] ∧ 1232 ≤ k ∧ k ≤ 512000747) ∧
    (∀ base wipe, b = post (.scrub base wipe) → 20542 ≤ k) ∧
    (gs = [] → 1232 ≤ k) := by
  cases q with
  | wire p =>
    obtain ⟨lo,hi⟩ := p.bounds.2.2.2 _ rfl
    exact ⟨by omega, by omega, fun _ eq => (by cases eq), fun _ _ _ => lo, fun _ => by omega⟩
  | hit ne p =>
    obtain ⟨lo,hi,_⟩ := p.bounds
    exact ⟨lo, by omega, fun _ eq => (by cases eq), fun _ _ eq => (by cases eq),
      fun h => (ne h).elim⟩
  | drain empty p fin =>
    obtain ⟨lo,hi⟩ := p.bounds.2.2.1 _ _ rfl
    rw [empty, Advance.ticks] at lo hi
    obtain ⟨minCost,maxCost,sent,shared⟩ := fin.bounds
    refine ⟨by omega, by omega, ?_, ?_, fun _ => by omega⟩
    · intro s eq
      have := sent s eq
      exact ⟨empty, by omega, by omega⟩
    · intro base wipe eq
      have := shared _ eq
      omega

#print axioms Finish.bounds
#print axioms Cycle.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
