import FormLang.Architecture.ServiceResidentAnswerPrefix

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)

private theorem deadline {d : Nat} (hd : d < 271) : whenZero d ≤ 678 :=
  (count_iff hd).mp (by rwa [(count_full (by decide : 678 ≤ 680)).mpr (Nat.le_refl _)])

/-- The byte projection includes the final sequence increment. -/
theorem Publication.slot {b e v k u} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (d : Nat) (hd : d < 271) :
    byte u.cpu (base e.frame.owner+d) = if delay e.response + whenZero d ≤ k then 0
      else byte b (base e.frame.owner+d) := by
  by_cases le : k ≤ delay e.response+680
  · have pos : 0 < whenZero d := by unfold whenZero; split <;> omega
    simp only [cleared (y := u.cpu) (p.prefix_memory r le) d hd,
      show (whenZero d ≤ k-delay e.response) ↔ (delay e.response + whenZero d ≤ k) by omega]
  have bound := (p.first k).1.mp (by rw [r]; exact nofun)
  rw [ite_eq_left (by have := deadline hd; omega)]
  have eq : k = delay e.response+681 := by omega
  subst k
  cases Option.some.inj (r.symm.trans p.path.run)
  change byte v _ = 0
  unfold byte
  rw [p.memory, Controller.publish, Publish.frame _ _ (by unfold cell base; omega)]
  exact (ServiceResidentPacked.cleared b _ p.initial.small).zero d hd

/-- A nonzero last byte witnesses necessity of the full erasure deadline. -/
theorem Publication.last {b e v k u} (p : Publication b e v)
    (r : run k (entry e.response b) = some u) (dirty : byte b (base e.frame.owner+270) ≠ 0) :
    (∀ d, d < 271 → byte u.cpu (base e.frame.owner+d) = 0) ↔ delay e.response+678 ≤ k := by
  constructor
  · intro h
    have z := h 270 (by decide)
    rw [p.slot r 270 (by decide), show whenZero 270 = 678 by rfl] at z
    exact Classical.byContradiction fun hn => dirty ((ite_eq_right hn).symm.trans z)
  · intro h d hd
    rw [p.slot r d hd, ite_eq_left (Nat.le_trans (Nat.add_le_add_left (deadline hd) _) h)]

#print axioms Publication.slot
#print axioms Publication.last

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
