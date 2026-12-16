import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

theorem select (t : Text c.base.m.mem) (st d : Status) (i : Nat) :
    Path st d 2 c 0x11e2ce i c (if testBit c.si c.r9 then 0x11e2d4 else 0x11e30d) i := by
  intro ax cx dx z f
  refine ⟨ax, cx, dx, z, testBit c.si c.r9, ?_⟩
  apply logStep (at_11e2ce t) rfl (by decide) rfl trivial
  apply logStep (at_11e2d2 t) rfl (by decide) rfl trivial
  simp only [Trail, act, point]
  split <;> simp_all only [↓reduceIte] <;> rfl

theorem advance (t : Text c.base.m.mem) (st d : Status) (i j : Nat)
    (id : c.r9 = j) (row : c.r10 = 0x11b808+16*j) (lt : j < 16) :
    Path st d 4 c 0x11e30d i {c with r9 := j+1, r10 := 0x11b808+16*(j+1)}
      (if j+1 = 16 then 0x11e31b else 0x11e2ce) i := by
  intro ax cx dx z f
  refine ⟨ax, cx, dx, j+1 == 16, f, ?_⟩
  apply logStep (at_11e30d t) rfl (by decide) rfl trivial
  apply logStep (at_11e311 t) rfl (by decide) rfl trivial
  apply logStep (at_11e315 t) rfl (by decide) rfl trivial
  apply logStep (at_11e319 t) rfl (by decide) rfl trivial
  have idx : (j+1)%2^32 = j+1 := Nat.mod_eq_of_lt (by omega)
  have stride : (c.r10+16)%2^64 = 0x11b808+16*(j+1) := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  simp only [Trail, act, point, id, idx, stride, beq_iff_eq]
  split <;> rfl

#print axioms select
#print axioms advance

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll