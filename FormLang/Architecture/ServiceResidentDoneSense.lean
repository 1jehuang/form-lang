import FormLang.Architecture.ServiceResidentDoneShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st : Status} {c : Core} {i cx : Nat}

private theorem tested (w : Field) (t : Text c.base.m.mem)
    (ax dx : Nat) (z f : Bool) : Trail st 3 (point c w.poll i ax cx dx z f)
      (point c (w.poll+8) (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x1e) == 0) f) := by
  cases w with
  | banner =>
    refine logStep (at_11e9a9 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e9ae t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e9af t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
  | count =>
    refine logStep (at_11eb9d t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eba2 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eba3 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]

private def txBranch : Field → Nat
  | .banner => 0x11e99a
  | .count => 0x11eb92

private theorem checkedTx (w : Field) (t : Text c.base.m.mem)
    (clean : st i &&& 0x1e = 0) (ax dx : Nat) (z f : Bool) :
    Trail st 5 (point c w.poll i ax cx dx z f)
      (point c (txBranch w) (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x20) == 0) f) := by
  have h := tested (st := st) (i := i) (cx := cx) w t ax dx z f
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  cases w with
  | banner =>
    refine logStep (at_11e9b1 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e998 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, ite_true, Hello.low]
    rfl
  | count =>
    refine logStep (at_11eba5 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eb90 t) rfl (by decide) rfl trivial ?_
    simp only [Trail, act, point, ite_true, Hello.low]
    rfl

theorem hit (w : Field) (t : Text c.base.m.mem) (r : Traffic.Ready st true i) :
    At st 6 c w.poll i cx c w.emit (i+1) cx := by
  intro ax dx z f
  have h := checkedTx (st := st) (i := i) (cx := cx) w t r.1 ax dx z f
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 0x20 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 1) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11e99a t) rfl (by decide) rfl trivial ?_
    rfl
  | count =>
    refine logStep (at_11eb92 t) rfl (by decide) rfl trivial ?_
    rfl

theorem bad (w : Field) (t : Text c.base.m.mem) (r : st i &&& 0x1e ≠ 0) :
    At st 5 c w.poll i cx c 0x11e450 (i+1) cx := by
  intro ax dx z f
  have h := tested (st := st) (i := i) (cx := cx) w t ax dx z f
  rw [beq_eq_false_iff_ne.mpr r] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 2) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11e9b1 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e9b3 t) rfl (by decide) rfl trivial ?_
    simp [Trail, act, point, Field.poll, Enroll.jump]
  | count =>
    refine logStep (at_11eba5 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11eba7 t) rfl (by decide) rfl trivial ?_
    simp [Trail, act, point, Field.poll, Enroll.jump]

theorem quiet (w : Field) (t : Text c.base.m.mem) (r : st i &&& 0x1e = 0 ∧ st i &&& 0x20 = 0) :
    At st 6 c w.poll i cx c w.afterTest (i+1) cx := by
  intro ax dx z f
  have h := checkedTx (st := st) (i := i) (cx := cx) w t r.1 ax dx z f
  rw [r.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,true,f,Trail.join (k := 1) h ?_⟩
  cases w with
  | banner =>
    refine logStep (at_11e99a t) rfl (by decide) rfl trivial ?_
    rfl
  | count =>
    refine logStep (at_11eb92 t) rfl (by decide) rfl trivial ?_
    rfl

#print axioms hit
#print axioms bad
#print axioms quiet

end FormLang.Architecture.ServiceResidentWitnessElf.Done
