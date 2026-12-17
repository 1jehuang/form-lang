import FormLang.Architecture.ServiceResidentRosterProjection
import FormLang.Architecture.ServiceResidentRosterPartition

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

open ServiceResidentWitnessElf

variable {b : Boot} {a z : Directory} {h : Header} {m n : Book} {u : State}

/-- Recover the actual mask from the overlapping bytes, before using it
for attribution. Neither slot zero nor any other fixed slot need be active. -/
theorem Checked.header {v} (c : Checked b a z h m n u) (r : Custody.Live (b.visit 0) v) :
    h = v.header := by
  obtain ⟨_,_,proof⟩ := Grant.verify c.start c.paid
  obtain ⟨t,forecast,test⟩ := r.matchInput
  change Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some t at forecast
  rw [(start_iff.mp c.start).2.1,proof.forecast] at forecast
  cases forecast
  exact (Conform.receipt r.path proof test).1

theorem Checked.covers {es} (c : Checked b a z h m n u) (cut : Cut (.boot b) es) :
    ∀ e ∈ es, e.frame.owner ∈ Sys.KResident.owners h.enabled := by
  cases cut with
  | stop => simp
  | live r k =>
    intro e mem
    rw [c.header r]
    obtain ⟨lt,bit⟩ := r.path.allowed.2 e (List.mem_of_mem_take mem)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr lt, bne_iff_ne.mpr
      (Sys.KReady.Progress.maskFlag_ne.mpr bit)⟩

/-- Each publication, even the last one on a failed exchange, belongs to
exactly the directory entry named by its checked slot. -/
theorem Checked.payer {es e} (c : Checked b a z h m n u) (cut : Cut (.boot b) es) (mem : e ∈ es) :
    ∃ p, b.seats.lookup e.frame.owner = some p ∧
      ∀ q, e ∈ select q (.boot b) es ↔ q = p := by
  obtain ⟨p,owner⟩ := c.enabled.mp (c.covers cut e mem)
  refine ⟨p,owner,fun q => ⟨?_,?_⟩⟩
  · intro hit
    cases idx : b.index q with
    | none => simp [select,idx] at hit
    | some i =>
      simp only [select,idx,owned,List.mem_filter,beq_iff_eq] at hit
      rw [hit.2] at idx
      exact Option.some.inj ((c.owner_iff.mpr (c.index_iff.mp idx)).symm.trans owner)
  · rintro rfl
    simp [select,c.index_iff.mpr (c.owner_iff.mp owner),owned,mem]

/-- No double charging and no unattributed publication, counting all
occurrences (not just the distinct rows), at any shared prefix. -/
theorem Checked.total {es} (c : Checked b a z h m n u) (cut : Cut (.boot b) es) (cost : Entry → Nat) :
    ((b.seats.map Prod.snd).map fun p => ((select p (.boot b) es).map cost).sum).sum =
      (es.map cost).sum := c.partition (c.covers cut) cost

#print axioms Checked.header
#print axioms Checked.covers
#print axioms Checked.payer
#print axioms Checked.total

end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
