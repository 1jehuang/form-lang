import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem tested (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (ax dx : Nat) (z f : Bool) :
    Trail st d 3 (point c 0x11e484 i ax cx dx z f)
      (point c 0x11e489 (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x1e) == 0) f) := by
  refine logStep (at_11e484 t) rfl (by decide) rfl trivial ?_
  change Trail st d 2 (point c 0x11e486 i ax cx (c.bx % 2^32) z f) _
  rw [bx]
  refine logStep (at_11e486 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e487 t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, show (0x3fd % 2^32 % 65536 == 0x3fd) = true by decide,
    ite_true, Hello.low]

private theorem clean (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (ok : st i &&& 0x1e = 0) (ax dx : Nat) (z f : Bool) :
    Trail st d 5 (point c 0x11e484 i ax cx dx z f)
      (point c 0x11e47d (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 1) == 0) f) := by
  have h := tested (st := st) (d := d) (i := i) (cx := cx) t bx ax dx z f
  rw [ok, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  refine logStep (at_11e489 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e47b t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, ite_true, Hello.low]
  rfl

theorem awake (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (r : Ready st false i) :
    At st d 6 c 0x11e484 i 1 c 0x11e48f (i+1) 1 := by
  intro ax dx z f
  have h := clean (st := st) (d := d) (i := i) (cx := 1) t bx r.1 ax dx z f
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 1 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, false, f, Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e47d t) rfl (by decide) rfl trivial rfl

theorem broken (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (bad : st i &&& 0x1e ≠ 0) :
    At st d 4 c 0x11e484 i 1 c 0x11e48b (i+1) 1 := by
  intro ax dx z f
  have h := tested (st := st) (d := d) (i := i) (cx := 1) t bx ax dx z f
  rw [beq_eq_false_iff_ne.mpr bad] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, false, f, Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e489 t) rfl (by decide) rfl trivial rfl

theorem quiet (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (q : miss st i) :
    At st d 6 c 0x11e484 i 1 c 0x11e47f (i+1) 1 := by
  intro ax dx z f
  have h := clean (st := st) (d := d) (i := i) (cx := 1) t bx q.1 ax dx z f
  rw [q.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, true, f, Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e47d t) rfl (by decide) rfl trivial rfl

theorem call (t : Text c.base.m.mem) (sp : c.sp = 0x11af90) :
    At st d 1 c 0x11e47f i 1 (called c) 0x1005f9 i 1 := by
  intro ax dx z f
  refine ⟨ax, dx, z, f, logStep (at_11e47f t) rfl (by decide) rfl sp ?_⟩
  simp only [Trail, act, point, called, sp]
  rfl

#print axioms awake
#print axioms broken
#print axioms quiet
#print axioms call

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
