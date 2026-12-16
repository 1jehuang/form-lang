import FormLang.Architecture.ServiceResidentRestartIssued
import FormLang.Architecture.ServiceResidentRestartRowBounds

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- The next boot must agree with this principal's projected endpoint. -/
theorem fork {p a ps z} (ok : replay p a ps = some z) {b : Visit} {h m s}
    (start : start? b.header b.initial = some (h,m)) (old : m.lookup b.slot = some s)
    (different : s ≠ z) (tail : List Part) : replay p a (ps ++ .boot b :: tail) = none := by
  cases full : replay p a (ps ++ .boot b :: tail) with
  | none => rfl
  | some w =>
    obtain ⟨x,first,rest⟩ := split.mp full
    rw [ok] at first
    cases first
    obtain ⟨_,head,_⟩ := (split (xs := [.boot b]) (ys := tail)).mp rest
    simp [replay, List.foldlM_cons] at head
    obtain ⟨_,_,_,_,init,found,_⟩ := Visit.run_iff.mp head
    rw [start] at init
    cases init
    exact (different (Option.some.inj (old.symm.trans found))).elim

/-- Even one projected charge forces the epoch past the starting snapshot. -/
theorem rollback {p a ps z es} (ok : replay p a ps = some z) (ch : Charged ps es)
    (used : es ≠ []) {b : Visit} {h m} (start : start? b.header b.initial = some (h,m))
    (old : m.lookup b.slot = some a) (tail : List Part) :
    replay p a (ps ++ .boot b :: tail) = none := by
  refine fork ok start old ?_ tail
  rintro rfl
  obtain ⟨_,_,link⟩ := issued ok
  have bound := (link es ch).charged.2.1
  exact (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (List.length_pos_iff.mpr used))) bound

#print axioms fork
#print axioms rollback

end FormLang.Architecture.ServiceResident.Grant.Restart
