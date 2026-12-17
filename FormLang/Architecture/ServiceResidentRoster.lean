import FormLang.Architecture.ServiceResidentRosterAmbiguity
import FormLang.Architecture.ServiceResidentRosterBoundary
import FormLang.Architecture.ServiceResidentRosterContinuity
import FormLang.Architecture.ServiceResidentRosterDistinct
import FormLang.Architecture.ServiceResidentRosterMissing
import FormLang.Architecture.ServiceResidentRosterSum
import FormLang.Architecture.ServiceResidentRosterTally

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

/-- Count occurrences (not distinct values) by specializing an arbitrary
cost to one. Zero-fuel cancellations still consume an epoch. -/
private theorem units (es : List Entry) : (es.map (fun _ => (1 : Nat))).sum = es.length := by
  induction es <;> simp_all [Nat.add_comm]

/-- Directory conservation at every common cut. A missing reply is not
a rollback. Separate the boot suffixes that were never published at
these cuts from reservations made outside a boot. -/
theorem Joint.conserve {a z log rows cuts} (c : Joint a z log rows) (o : Shared Cut log cuts) :
    let ps := principals log
    let issued := cuts.flatten
    let absent := (missed rows cuts).flatten
    let gaps := abandoned a log ps
    (issued.map Entry.charge).sum + (absent.map Entry.charge).sum +
      (gaps.map (fun j => Sys.KServiceRecovery.price j.q)).sum + balance z ps = balance a ps ∧
    epochs a ps + issued.length + absent.length + gaps.length = epochs z ps := by
  obtain ⟨fuel,epoch⟩ := c.tally (principals log)
  obtain ⟨_,_,bill⟩ := c.missing o
  have counts := c.sum (fun _ => 1)
  have split := bill (fun _ => 1)
  simp only [units] at counts split
  rw [c.sum Entry.charge,← bill Entry.charge] at fuel
  rw [counts,← split,← Nat.add_assoc] at epoch
  exact ⟨fuel,epoch⟩

/-- Check once for the complete roster. The same directory at a restart
boundary supports all principals, including accounts not in either boot. -/
theorem boundary {a z xs ys cuts} (ok : run a (xs ++ ys) = some z)
    (o : Shared Cut (xs ++ ys) cuts) :
    ∃ t front back, run a xs = some t ∧ run t ys = some z ∧ cuts = front ++ back ∧
      Shared Cut xs front ∧ Shared Cut ys back ∧
      ∀ p x, a p = some x → ∃ m y, t p = some m ∧ z p = some y ∧
        replay p x (parts p xs) = some m ∧ replay p m (parts p ys) = some y ∧
        history p (xs ++ ys) cuts = history p xs front ++ history p ys back ∧
        ∀ v, replay p x (parts p xs) = some v → v = m := by
  obtain ⟨t,l,r,link⟩ := checkpoint ok
  obtain ⟨front,back,eq,pre,post,delivered⟩ := o.boundary
  refine ⟨t,front,back,l,r,eq,pre,post,?_⟩
  intro p x hx
  obtain ⟨m,y,hm,hy,lx,rm,unique⟩ := link p x hx
  exact ⟨m,y,hm,hy,lx,rm,delivered p,unique⟩

#print axioms Joint.conserve
#print axioms boundary

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
