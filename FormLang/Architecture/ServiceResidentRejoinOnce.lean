import FormLang.Architecture.ServiceResidentRejoinAgenda

namespace FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
open Backend.X64
open Sys.KService (Bank Request)
open Sys.KResident (Entry)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServiceResidentDma (reserved)
open ServicePilotRestoreRaw (raw)
open Preemption (Device)
open Fence (Outside Probes)
open Interrupt (Mark Visit)
open Sys.KReady.Progress (mem_order order_nodup)
variable {row : Circulate.Row} {tail : List Entry}

theorem Remaining.bounds (plan : Remaining row tail) (fit : row.sel.r 13 < 2^16) :
    row.entry.frame.owner < 16 ∧ tail.length ≤ 15 ∧ ∀ e ∈ tail, row.entry.frame.owner ≠ e.frame.owner := by
  unfold Remaining at plan
  have small := plan.small
  obtain ⟨cs, last, run, owners⟩ := plan.drain
  have eq := owners.trans (run.finished small).ordered
  let ids := tail.map (fun e => e.frame.owner)
  have fresh : row.entry.frame.owner ∉ ids := by
    intro mem
    rw [show ids = _ from eq] at mem
    apply ((mem_order small).mp mem).2
    rw [Advance.remaining, Scheduler.unmark_flags fit]
    simp [Isa.upd]
  have unique : (row.entry.frame.owner :: ids).Nodup := by
    refine List.nodup_cons.mpr ⟨fresh, ?_⟩
    rw [show ids = _ from eq]
    exact order_nodup small _
  have sub : row.entry.frame.owner :: ids ⊆ List.range 16 := by
    intro j hj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hj with rfl | mem
    · exact small
    · rw [show ids = _ from eq] at mem
      exact ((mem_order small).mp mem).1
  have bound := unique.length_le_of_subset sub
  simp only [ids, List.length_cons, List.length_map, List.length_range] at bound
  exact ⟨small, by omega, fun e he h => fresh (List.mem_map.mpr ⟨e, he, h.symm⟩)⟩

#print axioms Remaining.bounds

end FormLang.Architecture.ServiceResidentWitnessElf.Rejoin
