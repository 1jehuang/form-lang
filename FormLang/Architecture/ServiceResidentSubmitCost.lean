import FormLang.Architecture.ServiceResidentSubmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

def packets (ps : List (Nat × Bytes)) := ps.flatMap fun p => putPacket p.2

def work : List (Nat × Bytes) → Nat
  | [] => 0
  | p :: ps => 34 + (if p.2.length = 0 then 0 else 2) + 15 * p.2.length + work ps

private theorem perPacket (ps : List (Nat × Bytes))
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

theorem bounds {h s b} (a : Batch.Valid h s b) :
    (packets b.packets).length ≤ 4320 ∧ work b.packets ≤ 64896 := by
  have count : b.packets.length ≤ 16 := by
    rw [← List.length_map (f := Prod.fst), a.ids, owners]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  obtain ⟨bytes, steps⟩ := perPacket _ a.sizes
  omega

theorem cost {h s b} (a : Batch.Valid h s b) {i j : Nat}
    (polls : j-i ≤ 1000000*(packets b.packets).length) :
    119 + work b.packets + 8*(j-i-(packets b.packets).length) ≤ 34560065015 := by
  obtain ⟨bytes, steps⟩ := bounds a
  omega

#print axioms bounds
#print axioms cost

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
