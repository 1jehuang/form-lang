import FormLang.Architecture.ServiceResidentSubmitFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident Sys.KReady.Progress

variable {r rs c cs b bs out}
    (a : Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) (r::rs) out)
    (h : r.hits = c :: cs)

include a h

-- The fixed 64-bit resident projection only, not hardware or C reachability.
private theorem firstScan : c.owner < 16 ∧ c.probes = c.owner + 1 := by
  cases a with
  | cons _ run _ _ =>
    rw [h] at run
    cases run with
    | step inv yes _ =>
      rcases inv.result (by decide) with ⟨k,lt,_,cost,pick⟩ | ⟨_,_,idle⟩
      · rw [pick.owner, Call.hit_probes cost, Sys.KReady.candidate]
        omega
      · have := idle.1
        omega

theorem probes : 1 ≤ c.probes ∧ c.probes ≤ 16 := by
  obtain ⟨lt,eq⟩ := firstScan a h
  omega

theorem distance : c.probes = c.owner + 1 := (firstScan a h).2

#print axioms probes
#print axioms distance
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
