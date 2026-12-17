import FormLang.Architecture.ServiceResidentCustodyRead
import FormLang.Architecture.ServiceResidentCustodySilence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)
private theorem bounded {b c a z} (r : Live b c) (ok : b.run a = some z) {k : Nat}
    (le : k ≤ c.log.length) :
    ∃ t ≤ Conform.rx c.dst, b.received (Raw.window c.data 0 t) ∧
      Charge.ledger (Raw.window c.data 0 t) = c.log.take k := by
  cases k with
  | zero => exact ⟨0,Nat.zero_le _,silent ok,rfl⟩
  | succ i =>
    rw [Capture.log, ← published, List.length_map] at le
    have hit := List.getElem?_eq_getElem (show i < (Fence.published c.rows c.legs).length from le)
    obtain ⟨bound,received,rows⟩ := r.at_row ok hit
    exact ⟨_,bound,received,rows⟩

/-- Publication counts past the last row saturate; the zero cut uses the
empty RX window. Positive cuts are witnessed at the last included row. -/
theorem Live.cut {b c a z} (r : Live b c) (ok : b.run a = some z) (k : Nat) :
    ∃ t ≤ Conform.rx c.dst, b.received (Raw.window c.data 0 t) ∧
      Charge.ledger (Raw.window c.data 0 t) = c.log.take k := by
  rcases Nat.le_total k c.log.length with le | le
  · exact bounded r ok le
  · rw [List.take_of_length_le le]
    simpa only [List.take_length] using bounded r ok (Nat.le_refl c.log.length)

/-- The replay check selects the correct snapshot at each boot. Each
subsequent charge is read before that row's ACK, including on refusal. -/
theorem Observed.charged {ps es p a z} (o : Observed ps es) (ok : replay p a ps = some z) :
    Charged ps es := by
  induction o generalizing a with
  | nil => exact .nil
  | @gap ps es g _ ih =>
    obtain ⟨_,_,tail⟩ := (Grant.Restart.split (xs := [.gap g]) (ys := ps)).mp ok
    exact .gap g (ih tail)
  | @empty ps es b _ _ ih =>
    obtain ⟨_,head,tail⟩ := (Grant.Restart.split (xs := [.boot b]) (ys := ps)).mp ok
    simp [replay,List.foldlM_cons,Grant.Restart.advance] at head
    exact initial head (ih tail)
  | @boot b c ps es r k _ ih =>
    obtain ⟨_,head,tail⟩ := (Grant.Restart.split (xs := [.boot b]) (ys := ps)).mp ok
    simp [replay,List.foldlM_cons,Grant.Restart.advance] at head
    obtain ⟨_,_,rx,rows⟩ := r.cut head k
    rw [← rows]
    exact .boot rx (ih tail)

#print axioms Live.cut
#print axioms Observed.charged

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
