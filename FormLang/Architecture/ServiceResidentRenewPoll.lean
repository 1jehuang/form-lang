import FormLang.Architecture.ServiceResidentRenewEnding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem farewell_walk {st d count j} {s : S}
    (p : Traffic.Walk st s.reads (farewell count) j true (farewell count))
    (a : d s.rx = 0) (b : d (s.rx+1) = 0) :
    ∃ lo hi, Mask.Seen st d s lo hi ∧ Mask.pair d s = 0 ∧
      Traffic.Walk st hi (Traffic.send (Sys.KResident.done count)) j true
        (Traffic.send (Sys.KResident.done count)) := by
  have zero : Mask.pair d s = 0 := by rw [Mask.pair, a, b]; rfl
  unfold farewell at p
  cases p with
  | move low rest =>
    cases rest with
    | move high send =>
      rename_i lo hi
      refine ⟨lo, hi, ⟨?_, ?_, ?_⟩, zero, send⟩
      · rw [a]; exact low
      · rw [b]; exact high
      · simp [zero]

theorem suffix {st nonce ops j k e a} (due : Notify.Due nonce st j ops e a k)
    (eq : ops = a.ops nonce e ++ Traffic.advance e.number ++ farewell e.number) :
    Traffic.Walk st k (farewell e.number) j true (farewell e.number) := by
  obtain ⟨tail, split, walk⟩ := due.rest
  have same : tail = farewell e.number := List.append_cancel_left (split.symm.trans eq)
  exact same ▸ walk

#print axioms farewell_walk
#print axioms suffix

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
