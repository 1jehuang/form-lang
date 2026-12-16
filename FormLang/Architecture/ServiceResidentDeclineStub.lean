import FormLang.Architecture.ServiceResidentDeclineFault
import FormLang.Architecture.ServiceResidentNoncePoll

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

private theorem ownerLimit (m : Nat) : (owners m).length ≤ 16 := by
  unfold owners
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Empty rows witness only the shape, not the contents of unconsumed input. -/
theorem shape {h m ps lane len} (a : Oversize h m ps lane len) :
    ∃ bs tail, Batch.Valid h h.start ⟨m,ps ++ (lane,bs)::tail⟩ := by
  obtain ⟨rest, rows⟩ := a.rows
  refine ⟨[], rest.map (fun i => (i, [])), a.nz, a.subset, a.fits, ?_, ?_, ?_⟩
  · simpa [Function.comp_def] using rows.symm
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hp
    rcases hp with prior | rfl | ⟨i, _, rfl⟩
    · exact a.sizes p prior
    · simp
    · simp
  · change 0 + (Sys.KReady.Progress.maskOrder 15 m).length < 2^64
    rw [(Sys.KReady.Progress.maskOrder_perm 15 m).length_eq]
    change 0 + (owners m).length < 2^64
    have := ownerLimit m
    omega

theorem Halt.bound {st i j xs} (a : Halt st i j xs) :
    i < j ∧ xs.length ≤ 269 ∧ j ≤ i+1000000*270 := by
  cases a with
  | poll short w p =>
    have size : xs.length ≤ 269 := by
      rcases short with small | ⟨n, ys, hn, hy, rfl⟩
      · omega
      · rw [List.length_append, putLE_length]
        omega
    obtain ⟨lo, hi⟩ := count w
    obtain ⟨step, cap⟩ := ServiceResident.Abort.bounds rfl p
    omega
  | wide _ _ w =>
    obtain ⟨lo, hi⟩ := count w
    rw [putLE_length] at lo hi ⊢
    omega

private theorem prefixCost (ps : List (Nat × Bytes))
    (sizes : ∀ p ∈ ps, p.2.length ≤ 268) :
    (packets ps).length ≤ 270 * ps.length ∧ work ps ≤ 4056 * ps.length := by
  induction ps with
  | nil => simp [packets, work]
  | cons p ps ih =>
    have size := sizes p (by simp)
    obtain ⟨bytes, steps⟩ := ih fun q h => sizes q (List.mem_cons_of_mem _ h)
    rw [show packets (p :: ps) = putPacket p.2 ++ packets ps from rfl,
      putPacket, List.length_append, List.length_append, putLE_length, work, List.length_cons]
    split <;> omega

theorem Fault.bound {h m st d i r j ps lane xs} (a : Fault h m st d i r j ps lane xs) :
    i < j ∧ j ≤ i+4320000000 ∧ (packets ps ++ xs).length < 4320 ∧ work ps ≤ 64896 := by
  obtain ⟨bs, tail, valid⟩ := a.order
  have limit := ownerLimit m
  have ids : (ps ++ (lane,bs)::tail).map Prod.fst = owners m := valid.ids
  rw [← ids, List.length_map, List.length_append, List.length_cons] at limit
  obtain ⟨bytes, steps⟩ := prefixCost ps fun p hp => valid.sizes p (List.mem_append_left _ hp)
  obtain ⟨k, w, halt⟩ := a.polls
  obtain ⟨lo, hi⟩ := count w
  obtain ⟨step, size, cap⟩ := halt.bound
  rw [List.length_append]
  omega

#print axioms shape
#print axioms Halt.bound
#print axioms Fault.bound

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
