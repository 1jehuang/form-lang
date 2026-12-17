import FormLang.Architecture.ServiceResidentPermitAdmit
import FormLang.Architecture.ServiceResidentPermitBits

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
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
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

/-- Characterize entry to the next packet search without a completed-run
assumption or any condition on traffic beyond the two mask bytes. -/
theorem search_iff (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Has enabled x e)
    (u w : Status) (irq : Mask.Supply) (ie : Bool) :
    (∃ k q, Renew.drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) = some (Notify.post (.active q)) ∧
      q.pc = 0x11e4c0) ↔
      requested a w ≠ 0 ∧
      (∀ i ∈ Sys.KResident.owners (requested a w), i ∈ Sys.KResident.owners enabled) ∧
      ∃ m s lo hi, Notify.Cycle r u w m (.send s) ∧ Sample u w irq s lo hi := by
  constructor
  · rintro ⟨k,q,run,pc⟩
    have h := (observe r lit permit ie).mpr ⟨run,pc⟩
    obtain ⟨m,s,lo,prior,_,_,_,p,_⟩ := h.arrival
    exact ⟨h.nonempty, fun _ sel => (h.owner sel).2, m,s,lo,q.reads,prior,
      p.polls.low,p.polls.high,p.interrupts⟩
  · rintro ⟨nz,owners,m,s,lo,hi,prior,sample⟩
    have ok : requested a w &&& enabled = requested a w := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨i,row,no⟩ := (denied_iff a w enabled).mp bad
      exact no (owners i row)
    obtain ⟨q,h,_⟩ := accept permit lit prior sample nz ok
    exact ⟨_,q,(observe r lit permit ie).mp h⟩

/-- One unapproved owner rules out the whole mask, even if the other
owners are allowed. No availability or interrupt hypothesis. -/
theorem excluded (r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z)
    (lit : Renew.Literal x.m.mem) (permit : Has enabled x e)
    {i : Nat} (sel : i ∈ Sys.KResident.owners (requested a w))
    (no : i ∉ Sys.KResident.owners enabled) (pc : q.pc = 0x11e4c0) :
    Renew.drive origin ie u w irq k (Notify.beginAt v a.first (Echo.cursor a) a.out) ≠
      some (Notify.post (.active q)) := by
  intro run
  exact no (((observe r lit permit ie).mpr ⟨run,pc⟩).owner sel).2

#print axioms search_iff
#print axioms excluded

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
