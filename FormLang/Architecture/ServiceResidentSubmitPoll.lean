import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)

variable {st d : Status} {c : Core} {i cx : Nat}

private def rxTest : Field → Nat
  | .low => 0x11e4e8 | .high => 0x11e798 | .payload => 0x11e7e8

private theorem sense (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (ax dx : Nat) (z f : Bool) :
    Trail st d 4 (point c a.poll i ax cx dx z f)
      (point c (if st i &&& 0x1e == 0 then rxTest a else a.poll+7) (i+1)
        (Hello.sampled ax (st i)) cx 0x3fd (st i &&& 0x1e == 0) false) := by
  have portOk : c.bx % 2^32 = 0x3fd := by rw [bx]
  cases a
  · refine logStep (at_11e4f9 t) rfl (by unfold site; decide) rfl trivial ?_
    change Trail st d 3 (point c 0x11e4fb i ax cx (c.bx % 2^32) z f) _
    rw [portOk]
    refine logStep (at_11e4fb t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e4fc t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e4fe t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low, BEq.rfl, ite_true]
    split <;> rfl
  · refine logStep (at_11e7a5 t) rfl (by unfold site; decide) rfl trivial ?_
    change Trail st d 3 (point c 0x11e7a7 i ax cx (c.bx % 2^32) z f) _
    rw [portOk]
    refine logStep (at_11e7a7 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e7a8 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e7aa t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low, BEq.rfl, ite_true]
    split <;> rfl
  · refine logStep (at_11e7f9 t) rfl (by unfold site; decide) rfl trivial ?_
    change Trail st d 3 (point c 0x11e7fb i ax cx (c.bx % 2^32) z f) _
    rw [portOk]
    refine logStep (at_11e7fb t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e7fc t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e7fe t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low, BEq.rfl, ite_true]
    split <;> rfl

private def retryPC : Field → Nat
  | .low => 0x11e4f0 | .high => 0x11e79c | .payload => 0x11e7f0

private theorem cleanPoll (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (z : st i &&& 0x1e = 0) :
    At st d 6 c a.poll i cx c (if st i &&& 1 == 0 then retryPC a else a.get) (i+1) cx := by
  intro ax dx g f
  have h := sense (st := st) (d := d) (i := i) (cx := cx) a t bx ax dx g f
  simp only [z, BEq.rfl, ite_true] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, st i &&& 1 == 0, false, h.join (k := 2) ?_⟩
  cases a
  · refine logStep (at_11e4e8 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e4ea t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl
  · refine logStep (at_11e798 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e79a t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl
  · refine logStep (at_11e7e8 t) rfl (by unfold site; decide) rfl trivial ?_
    refine logStep (at_11e7ea t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Hello.low]
    split <;> rfl

theorem hit (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (r : Traffic.Ready st false i) :
    At st d 6 c a.poll i cx c a.get (i+1) cx := by
  have m : st i &&& 1 ≠ 0 := r.2
  simpa only [beq_iff_eq, ite_eq_right m] using cleanPoll (d := d) (cx := cx) a t bx r.1

theorem bad (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (e : st i &&& 0x1e ≠ 0) :
    At st d 5 c a.poll i cx c 0x11e450 (i+1) cx := by
  intro ax dx g f
  have h := sense (st := st) (d := d) (i := i) (cx := cx) a t bx ax dx g f
  simp only [beq_iff_eq, ite_eq_right e] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, st i &&& 0x1e == 0, false, h.join (k := 1) ?_⟩
  cases a
  · refine logStep (at_11e500 t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Field.poll]; rfl
  · refine logStep (at_11e7ac t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Field.poll]; rfl
  · refine logStep (at_11e800 t) rfl (by unfold site; decide) rfl trivial ?_
    simp only [Trail, act, point, Field.poll]; rfl

theorem quiet (a : Field) (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (z : st i &&& 0x1e = 0) (m : st i &&& 1 = 0) :
    At st d 6 c a.poll i cx c (match a with
      | .low => 0x11e4f0 | .high => 0x11e79c | .payload => 0x11e7f0) (i+1) cx := by
  have h := cleanPoll (d := d) (cx := cx) a t bx z
  rw [ite_eq_left (beq_iff_eq.mpr m)] at h
  cases a <;> exact h

#print axioms hit
#print axioms bad
#print axioms quiet

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
