import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

theorem alloc (t : Text c.base.m.mem) (st d : Status) (i : Nat) (sp : c.sp = 0x11b018) :
    Path st d 2 c 0x11e265 i {c with sp := 0x11af90, di := 0x11afcc} 0x11e271 i := by
  intro ax cx dx z f
  refine ⟨ax,cx,dx,false,f,?_⟩
  refine logStep (at_11e265 t) rfl (by decide) rfl trivial ?_
  let v := (c.sp+2^64-0x88)%2^64
  have hv : v = 0x11af90 := by unfold v; rw [sp]
  change Trail st d 1 (point {c with sp := v} 0x11e26c i ax cx dx (v == 0) f) _
  rw [hv]
  refine logStep (at_11e26c t) rfl (by decide) rfl trivial ?_
  rfl

def saved (c : Core) (m : Nat) :=
  {c with base := c.base.setM 0x11aff0 (c.bp % 2^64), si := m, r10 := 0x11b808, r9 := 0}

theorem guard (t : Text c.base.m.mem) (st d : Status) (i m : Nat) (sp : c.sp = 0x11af90)
    (read : maskAt c.base.m.mem 0x11afcc = m) (fit : m < 2^16) :
    Path st d 6 c 0x11e2b6 i (saved c m) (if m = 0 then 0x11e2f3 else 0x11e2ce) i := by
  intro ax cx dx z f
  refine ⟨ax,cx,dx,m == 0,f,?_⟩
  refine logStep (at_11e2b6 t) rfl (by decide) rfl sp ?_
  refine logStep (at_11e2bb t) rfl (by decide) rfl sp ?_
  have post := t.spill (p := 0x11aff0) (by decide) (by decide) (c.bp % 2^64)
  change Trail st d 4 (point {c with
    base := c.base.setM ((c.sp+0x60)%2^64) (c.bp%2^64)
    si := maskAt c.base.m.mem ((c.sp+0x3c)%2^64)} 0x11e2c0 i ax cx dx z f) _
  rw [show (c.sp + 0x3c) % 2^64 = 0x11afcc by rw [sp], read,
    show (c.sp + 0x60) % 2^64 = 0x11aff0 by rw [sp]]
  refine logStep (at_11e2c0 post) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e2c6 post) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e2c9 post) rfl (by decide) rfl trivial ?_
  change Trail st d 1 (point (saved c m) 0x11e2cc i ax cx dx (m%2^16 == 0) f) _
  rw [Nat.mod_eq_of_lt fit]
  refine logStep (at_11e2cc post) rfl (by decide) rfl trivial ?_
  simp only [Trail, act, point, beq_iff_eq]
  split <;> rfl

#print axioms alloc
#print axioms guard
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
