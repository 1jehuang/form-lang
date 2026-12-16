import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

variable {st d : Status} {c : Core} {i cx : Nat}

local macro "advanceStart " h:term : tactic =>
  `(tactic| refine logStep $h rfl (by unfold site; decide) rfl trivial ?_)

theorem init (t : Text c.base.m.mem) : At st d 3 c 0x11e4c0 i cx
    {c with di := 0x11c103, r10 := 0x600400, r9 := 0} 0x11e4ce i cx := by
  intro ax dx z f
  refine ⟨ax, dx, true, false, ?_⟩
  advanceStart (at_11e4c0 t)
  advanceStart (at_11e4c5 t)
  advanceStart (at_11e4cb t)
  rfl

theorem test (t : Text c.base.m.mem) : At st d 2 c 0x11e4ce i cx c
    (if Enroll.testBit c.bp c.r9 then 0x11e4d4 else 0x11e529) i cx := by
  intro ax dx z f
  refine ⟨ax, dx, z, Enroll.testBit c.bp c.r9, ?_⟩
  advanceStart (at_11e4ce t)
  advanceStart (at_11e4d2 t)
  cases h : Enroll.testBit c.bp c.r9 <;> simp only [Trail, act, point, h] <;> rfl

private theorem tagAddress (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0) :
    row (before c.di 3) ∧ before c.di 3 = c.di - 3 := by
  unfold row before
  omega

theorem vacant (t : Text c.base.m.mem) (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (empty : Scrub.Low.byte c.base (c.di-3) = 0) :
    At st d 4 c 0x11e4d4 i cx {c with si := 1000000} 0x11e4f9 i cx := by
  intro ax dx z f
  obtain ⟨ok, addr⟩ := tagAddress lo hi
  refine ⟨ax, dx, true, false, ?_⟩
  refine logStep (at_11e4d4 t) rfl (by unfold site; decide) rfl ok ?_
  advanceStart (at_11e4d8 t)
  simp only [act, point, addr, empty, beq_self_eq_true, ite_true]
  advanceStart (at_11e4de t)
  advanceStart (at_11e4e3 t)
  rfl

theorem occupied (t : Text c.base.m.mem) (lo : 0x11c103 ≤ c.di) (hi : c.di < 0x11d1f0)
    (busy : Scrub.Low.byte c.base (c.di-3) ≠ 0) :
    At st d 2 c 0x11e4d4 i cx c 0x11e450 i cx := by
  intro ax dx z f
  obtain ⟨ok, addr⟩ := tagAddress lo hi
  refine ⟨ax, dx, false, false, ?_⟩
  refine logStep (at_11e4d4 t) rfl (by unfold site; decide) rfl ok ?_
  advanceStart (at_11e4d8 t)
  simp only [Trail, act, point, addr, beq_eq_false_iff_ne.mpr busy, Bool.false_eq_true, ite_false]
  rfl

#print axioms init
#print axioms test
#print axioms vacant
#print axioms occupied

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
