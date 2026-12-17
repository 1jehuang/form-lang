import FormLang.Architecture.ServiceResidentRenewTotal
import FormLang.Architecture.ServiceResidentRenewClock
import FormLang.Architecture.ServiceResidentRenewReader

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}

/-- Only a *complete* NEXT can proceed to a new mask. Wire refusals
already contain the whole teardown and do not consult another input. -/
inductive Cycle (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (u w : Status) (irq : Mask.Supply) : Nat → Notify.Phase → Prop where
  | wire {m base wipe} : Notify.Cycle r u w m (Notify.post (.scrub base wipe)) →
      Cycle r u w irq m (Notify.post (.scrub base wipe))
  | later {m s h q} : Notify.Cycle r u w m (.send s) → Reader ram origin nonce e a bank s →
      Decision origin e.number u w irq s h q →
      Cycle r u w irq (m + (h + Done.extra q)) (Notify.post (Done.finalState q))

/-- The two other alternatives have no terminal result. Silence permits
every finite prefix; a missing wake only permits a bounded prefix. -/
def Behavior (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (u w : Status) (irq : Mask.Supply) :=
  (∃ k b, Cycle r u w irq k b) ∨
  ∃ m s, Notify.Cycle r u w m (.send s) ∧ Reader ram origin nonce e a bank s ∧
    (Mask.Forever u w irq s ∨ ∃ h q, Mask.Stuck u w irq s h q)

theorem total (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z) (m : Literal x.m.mem)
    (u w : Status) (irq : Mask.Supply) : Behavior r u w irq := by
  obtain ⟨_,_,p⟩ := r.total u w
  cases p with
  | wire old => exact .inl ⟨_,_,.wire (.wire old)⟩
  | hit ne _ => exact (ne rfl).elim
  | drain empty old next =>
    cases next with
    | refused outcome recov => exact .inl ⟨_,_,.wire (.drain empty old (.refused outcome recov))⟩
    | sent ok =>
      have p := Notify.Cycle.drain (r := r) (w := w) empty old (.sent ok)
      have a := reader r m p
      rcases a.ready.total u w irq with inf | park | ⟨_,_,decision⟩
      · exact .inr ⟨_,_,p,a,.inl inf⟩
      · exact .inr ⟨_,_,p,a,.inr park⟩
      · exact .inl ⟨_,_,.later p a decision⟩

#print axioms Cycle
#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
