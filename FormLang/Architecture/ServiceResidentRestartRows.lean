import FormLang.Architecture.ServiceResidentRestartDefs
import FormLang.Architecture.ServiceResidentReview

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private theorem mapped {xs} (p : Nat) (ok : AllPaid xs) : AllPaid (xs.map (record p)) := by
  induction ok with
  | nil => exact .nil
  | cons _ ih => exact .cons ih

/-- Join the projected charge prefix to the *same* approvals regardless
of whether any of the replies or ACKs made it back to the host. -/
theorem paid_rows {h m ts u n bs t} (v : Verified h m ts u n bs t) (p i : Nat) :
    ∃ log, Rate.Trace p (view m i) log (view n i) ∧ AllPaid log ∧
      (log.filterMap granted).map Job.f =
        (((bs.flatMap Batch.submitted).filter fun f => i == f.owner).map (frame p)) ∧
      ∀ es, (∃ more, t.entries = es ++ more) →
        ∃ js rest, log.filterMap granted = js ++ rest ∧ Rows p (owned i es) js := by
  obtain ⟨log,l,all,frames⟩ := v.paid i
  refine ⟨log.map (record p), relabel l.steps p, mapped p all, ?_, ?_⟩
  · rw [approvals, ← frames, List.map_map, List.map_map]
    rfl
  intro es cut
  obtain ⟨more,eq⟩ := cut
  have m := l.matched v.run frames
  have c := chain l.steps l.live
  rw [l.start] at c
  have r := replies v.run.history c ((Grant.owners v.run i).trans frames.symm)
  rw [eq,owned,List.filter_append] at m r
  obtain ⟨done,rest,part,prefixRows⟩ := m.cut
  obtain ⟨f,posts,cost,spent⟩ := prefixRows.rows
  have len := prefixRows.length
  rw [part,List.map_append,List.map_append] at r
  have same : (owned i es).map Entry.response = done.map answer := by
    exact List.append_inj_left r (by rw [List.length_map,List.length_map]; exact len)
  refine ⟨done.map (job p),rest.map (job p),?_,?_,?_,?_,?_,spent⟩
  · rw [approvals,part,List.map_append]
  · have equal := congrArg (List.map (frame p)) f
    rw [List.map_map,List.map_map] at equal
    rw [List.map_map]; exact equal
  · rw [List.map_map]; exact same
  · rw [List.map_map]; exact posts
  · rw [List.map_map]; exact cost

theorem rows {h m ts u n bs t} (v : Verified h m ts u n bs t) (p i : Nat) :
    ∃ log, Rate.Trace p (view m i) log (view n i) ∧
      (log.filterMap granted).map Job.f =
        (((bs.flatMap Batch.submitted).filter fun f => i == f.owner).map (frame p)) ∧
      ∀ es, (∃ more, t.entries = es ++ more) →
        ∃ js rest, log.filterMap granted = js ++ rest ∧ Rows p (owned i es) js := by
  obtain ⟨log,tr,_,packets,cuts⟩ := paid_rows v p i
  exact ⟨log,tr,packets,cuts⟩

#print axioms paid_rows
#print axioms rows

end FormLang.Architecture.ServiceResident.Grant.Restart
