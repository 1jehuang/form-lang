import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Traffic

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem tested (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (ax dx : Nat) (z f : Bool) : Trail st d 3 (point c 0x11e428 i ax cx dx z f)
      (point c 0x11e42d (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 0x1e) == 0) f) := by
  refine logStep (at_11e428 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e42a t) rfl (by decide) (by simp [port, act, point, bx]) trivial ?_
  change Trail st d 1 (act st d .input 1 (point c 0x11e42a i ax cx (c.bx % 2^32) z f)) _
  rw [bx]
  refine logStep (at_11e42b t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, show 0x3fd % 2^32 = 0x3fd by decide,
    show (0x3fd % 65536 == 0x3fd) = true by decide, ite_true, Hello.low]

private theorem checkedRx (t : Text c.base.m.mem) (bx : c.bx = 0x3fd)
    (clean : st i &&& 0x1e = 0) (ax dx : Nat) (z f : Bool) :
    Trail st d 5 (point c 0x11e428 i ax cx dx z f)
      (point c 0x11e431 (i+1) (Hello.sampled ax (st i)) cx 0x3fd ((st i &&& 1) == 0) f) := by
  have h := tested (st := st) (d := d) (i := i) (cx := cx) t bx ax dx z f
  rw [clean, beq_self_eq_true] at h
  refine Trail.join (k := 2) h ?_
  refine logStep (at_11e42d t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e42f t) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, ite_true, Hello.low]

theorem seek (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (r : Ready st false i) :
    At st d 6 c 0x11e428 i cx c 0x11e48f (i+1) cx := by
  intro ax dx z f
  have h := checkedRx (st := st) (d := d) (i := i) (cx := cx) t bx r.1 ax dx z f
  rw [beq_eq_false_iff_ne.mpr (show st i &&& 1 ≠ 0 from r.2)] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e431 t) rfl (by decide) rfl trivial rfl

theorem fault (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (bad : st i &&& 0x1e ≠ 0) :
    At st d 4 c 0x11e428 i cx c 0x11e48b (i+1) cx := by
  intro ax dx z f
  have h := tested (st := st) (d := d) (i := i) (cx := cx) t bx ax dx z f
  rw [beq_eq_false_iff_ne.mpr bad] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,false,f,Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e42d t) rfl (by decide) rfl trivial rfl

private theorem missed (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (q : miss st i) :
    At st d 6 c 0x11e428 i cx c 0x11e433 (i+1) cx := by
  intro ax dx z f
  have h := checkedRx (st := st) (d := d) (i := i) (cx := cx) t bx q.1 ax dx z f
  rw [q.2, beq_self_eq_true] at h
  refine ⟨Hello.sampled ax (st i),0x3fd,true,f,Trail.join (k := 1) h ?_⟩
  exact logStep (at_11e431 t) rfl (by decide) rfl trivial rfl

theorem sleep (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (q : miss st i) :
    At st d 10 c 0x11e428 i 1 {c with si := 1000000} 0x11e47f (i+1) 1 := by
  refine At.join (k := 4) (missed t bx q) ?_
  intro ax dx z f
  refine ⟨ax,dx,false,f,?_⟩
  refine logStep (at_11e433 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e438 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e43a t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e43c t) rfl (by decide) rfl trivial ?_
  rfl

theorem start (t : Text c.base.m.mem) (bx : c.bx = 0x3fd) (q : miss st i) :
    At st d 9 c 0x11e428 i 0 {c with si := 1000000} 0x11e44b (i+1) 0 := by
  refine At.join (k := 3) (missed t bx q) ?_
  intro ax dx z f
  refine ⟨ax,dx,true,f,?_⟩
  refine logStep (at_11e433 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e438 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e43a t) rfl (by decide) rfl trivial ?_
  rfl

#print axioms seek
#print axioms fault
#print axioms sleep
#print axioms start

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
