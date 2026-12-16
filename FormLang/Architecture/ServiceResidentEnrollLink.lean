import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {c : Core}

theorem address (t : Text c.base.m.mem) (st d : Status) (i : Nat)
    (l : 0x11b808 ≤ c.r10) (h : c.r10 ≤ 0x11b8f8) :
    Path st d 1 c 0x11e2d4 i {c with r8 := c.r10-8} 0x11e2d8 i := by
  intro ax cx dx z f
  refine ⟨ax,cx,dx,z,f,logStep (at_11e2d4 t) rfl (by decide) rfl trivial ?_⟩
  have eq : (c.r10+2^64-8)%2^64 = c.r10-8 := by omega
  rw [← eq]
  rfl

theorem limit (t : Text c.base.m.mem) (st d : Status) (i : Nat) (h : c.r10 ≤ 0x11b8f8) :
    Path st d 1 c 0x11e35f i {c with bp := c.r10+8} 0x11e363 i := by
  intro ax cx dx z f
  refine ⟨ax,cx,dx,z,f,logStep (at_11e35f t) rfl (by decide) rfl trivial ?_⟩
  rw [← Nat.mod_eq_of_lt (show c.r10+8 < 2^64 by omega)]
  rfl

theorem banner (t : Text c.base.m.mem) (st d : Status) (i : Nat) :
    Path st d 1 c 0x11e31b i {c with r8 := 0x1007c8} 0x11e321 i := by
  intro ax cx dx z f
  exact ⟨ax,cx,dx,z,f,logStep (at_11e31b t) rfl (by decide) rfl trivial rfl⟩

theorem echo (t : Text c.base.m.mem) (st d : Status) (i : Nat) :
    Path st d 1 c 0x11e3ad i {c with r8 := 0x11b408} 0x11e3b3 i := by
  intro ax cx dx z f
  exact ⟨ax,cx,dx,z,f,logStep (at_11e3ad t) rfl (by decide) rfl trivial rfl⟩

#print axioms address
#print axioms limit
#print axioms banner
#print axioms echo

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll