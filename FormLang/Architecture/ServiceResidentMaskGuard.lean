import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {c : Core} {i cx : Nat}

private theorem checked {a b : UInt8} (t : Text c.base.m.mem) (sp : c.sp = 0x11af90)
    (rd : Enroll.maskAt c.base.m.mem 0x11afce = word a b) (ax dx : Nat) (z f : Bool) :
    let m := word a b
    let v := ((c.r15 % 2^32) ^^^ (2^32-1)) &&& m
    Trail st d 5 (point c 0x11e4a6 i ax cx dx z f)
      (point (pins c m) 0x11e4b5 i ax v dx (v == 0) f) := by
  refine logStep (at_11e4a6 t) rfl (by decide) rfl sp ?_
  refine logStep (at_11e4ab t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e4ae t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e4b0 t) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e4b3 t) rfl (by decide) rfl trivial ?_
  have load : Enroll.maskAt c.base.m.mem ((c.sp+0x3e)%2^64) = word a b := by
    rw [sp]; exact rd
  have fit : word a b < 2^32 := Nat.lt_trans (small a b) (by decide)
  have inv : (c.r15 % 2^32) ^^^ (2^32-1) < 2^32 :=
    Nat.xor_lt_two_pow (Nat.mod_lt _ (by decide)) (by decide)
  simp only [Trail, act, point, pins, load, Nat.mod_mod, Nat.mod_eq_of_lt inv,
    Nat.mod_eq_of_lt fit]
  <;> rfl

theorem guard {a b : UInt8} (t : Text c.base.m.mem) (sp : c.sp = 0x11af90)
    (rd : Enroll.maskAt c.base.m.mem 0x11afce = word a b) :
    let m := word a b
    let v := ((c.r15 % 2^32) ^^^ (2^32-1)) &&& m
    if m &&& c.r15 = m then
      At st d 8 c 0x11e4a6 i 0 (pins c m) (if m = 0 then 0x11e989 else 0x11e4c0) i 0
    else At st d 6 c 0x11e4a6 i 0 (pins c m) 0x11e48b i v := by
  dsimp only
  split
  · rename_i ok
    intro ax dx z f
    have h := checked (st := st) (d := d) (i := i) (cx := 0) t sp rd ax dx z f
    dsimp only at h
    rw [(subset c.r15 a b).mpr ok, beq_self_eq_true] at h
    refine ⟨ax,dx,word a b == 0,f,Trail.join (k := 3) h ?_⟩
    refine logStep (at_11e4b5 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e4b7 t) rfl (by decide) rfl trivial ?_
    refine logStep (at_11e4ba t) rfl (by decide) rfl trivial ?_
    change Trail st d 0 (act st d (.je false 1225) 6
      (point (pins c (word a b)) 0x11e4ba i ax 0 dx (word a b % 2^16 == 0) f)) _
    rw [Nat.mod_eq_of_lt (small a b)]
    split
    · rename_i zero; rw [zero]; rfl
    · rename_i nz; rw [beq_eq_false_iff_ne.mpr nz]; rfl
  · rename_i no
    intro ax dx z f
    have h := checked (st := st) (d := d) (i := i) (cx := 0) t sp rd ax dx z f
    dsimp only at h
    rw [beq_eq_false_iff_ne.mpr (mt (subset c.r15 a b).mp no)] at h
    exact ⟨ax,dx,false,f,Trail.join (k := 1) h
      (logStep (at_11e4b5 t) rfl (by decide) rfl trivial rfl)⟩

#print axioms guard

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
