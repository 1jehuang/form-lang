import FormLang.Architecture.ServiceResidentNotifyRow

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat} {b : Phase}
variable {r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z}

theorem Cycle.execute (h : Cycle r u w k b) (ie : Bool) (irq : Mask.Supply) :
    drive origin ie u w irq k (beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Final b := by
  cases h with
  | wire p =>
    obtain ⟨run, stop⟩ := p.execute ie irq
    exact ⟨drive_prior run, stop⟩
  | hit ne p =>
    cases gs with
    | nil => exact False.elim (ne rfl)
    | cons =>
      obtain ⟨run, stop⟩ := p.execute ie irq
      exact ⟨drive_prior run, stop⟩
  | drain empty p q =>
    subst gs
    obtain ⟨run, stop⟩ := q.execute ie irq
    exact ⟨append (drive_prior (p.execute ie irq).1) run, stop⟩

theorem Cycle.unique (h : Cycle r u w k b) {m b'} (g : Cycle r u w m b') :
    k = m ∧ b = b' := by
  obtain ⟨p, hp⟩ := h.execute false (fun _ => none)
  obtain ⟨q, hq⟩ := g.execute false (fun _ => none)
  have eq := (exact_time q hq k).2.1.mp ⟨b, p, hp⟩
  subst m
  exact ⟨rfl, Option.some.inj (p.symm.trans q)⟩

theorem Row.observed (r : Row ram origin f nonce st d j ops x e c gs a v bank fs t n z)
    (ie : Bool) (irq : Mask.Supply) : Cycle r u w k b ↔
    drive origin ie u w irq k (beginAt v a.first (Echo.cursor a) a.out) = some b ∧ Final b := by
  refine ⟨fun h => h.execute ie irq, ?_⟩
  rintro ⟨run, stop⟩
  obtain ⟨m, b', h⟩ := r.total u w
  obtain ⟨q, hq⟩ := h.execute ie irq
  have eq := (exact_time q hq k).2.1.mp ⟨b, run, stop⟩
  subst m
  have same := Option.some.inj (q.symm.trans run)
  subst b'
  exact h

#print axioms Cycle.execute
#print axioms Cycle.unique
#print axioms Row.observed

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
