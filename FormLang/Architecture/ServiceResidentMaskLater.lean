import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem testedLater (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (ax dx : Nat) (z f : Bool) :
    Trail st d 3 (point c 0x11e440 i ax cx dx z f)
      (point c 0x11e445 (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x1e) == 0) f) := by
  refine logStep (at_11e440 t) rfl (by decide) rfl trivial ?_
  change Trail st d 2 (point c 0x11e442 i ax cx (c.bx % 2^32) z f) _
  rw [bx]
  refine logStep (at_11e442 t) rfl (by decide) rfl trivial ?_
  change Trail st d 1 (point c 0x11e443 (i+1) (Hello.sampled ax (st i)) cx 0x3fd z f) _
  refine logStep (at_11e443 t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, Hello.low]

private theorem cleanLater (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (clean : st i &&& 0x1e = 0) (ax dx : Nat) (z f : Bool) :
    Trail st d 5 (point c 0x11e440 i ax cx dx z f)
      (point c 0x11e449 (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 1) == 0) f) := by
  have h := testedLater (st := st) (d := d) (i := i) (cx := cx) t bx ax dx z f
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  refine logStep (at_11e445 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e447 t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, ite_true, Hello.low]

theorem retry (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (r : Ready st false i) :
    At st d 6 c 0x11e440 i 0 c 0x11e48f (i+1) 0 := by
  intro ax dx z f
  have h := cleanLater (st := st) (i := i) (d := d) (cx := 0) t bx r.1 ax dx z f
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 1 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, false, f, h.join (k := 1) ?_⟩
  exact logStep (at_11e449 t) rfl (by decide) rfl trivial rfl

theorem error (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (bad : st i &&& 0x1e ≠ 0) :
    At st d 4 c 0x11e440 i 0 c 0x11e450 (i+1) 0 := by
  intro ax dx z f
  have h := testedLater (st := st) (i := i) (d := d) (cx := 0) t bx ax dx z f
  rw [beq_eq_false_iff_ne.mpr bad] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, false, f, h.join (k := 1) ?_⟩
  exact logStep (at_11e445 t) rfl (by decide) rfl trivial rfl

theorem again (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (q : miss st i) :
    At st d 6 c 0x11e440 i 0 c 0x11e44b (i+1) 0 := by
  intro ax dx z f
  have h := cleanLater (st := st) (i := i) (d := d) (cx := 0) t bx q.1 ax dx z f
  rw [q.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i), 0x3fd, true, f, h.join (k := 1) ?_⟩
  exact logStep (at_11e449 t) rfl (by decide) rfl trivial rfl

theorem dec {n : Nat} (t : Text c.base.m.mem) (si : c.si = n+1) (lt : n < 1000000) :
    At st d 2 c 0x11e44b i 0 {c with si := n} (if n = 0 then 0x11e450 else 0x11e440) i 0 := by
  intro ax dx z f
  have eq : (c.si+2^32-1)%2^32 = n := by
    rw [si, Nat.add_right_comm n 1, Nat.add_sub_cancel, Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_trans lt (by decide : 1000000 < 2^32))]
  refine ⟨ax, dx, n == 0, f, ?_⟩
  refine logStep (at_11e44b t) rfl (by decide) rfl trivial ?_
  let v := (c.si+2^32-1)%2^32
  change Trail st d 1 (point {c with si := v} 0x11e44e i ax 0 dx (v == 0) f) _
  rw [show v = n from eq]
  by_cases h : n = 0
  · rw [ite_eq_left h, h]
    exact logStep (at_11e44e t) rfl (by decide) rfl trivial rfl
  · rw [ite_eq_right h, beq_eq_false_iff_ne.mpr h]
    exact logStep (at_11e44e t) rfl (by decide) rfl trivial rfl

#print axioms retry
#print axioms error
#print axioms again
#print axioms dec

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
