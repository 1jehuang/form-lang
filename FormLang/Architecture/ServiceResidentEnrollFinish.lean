import FormLang.Architecture.ServiceResidentEnrollRun
import FormLang.Architecture.ServiceResidentEnrollKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

def spill (c : Core) : Core :=
  let a := c.base.setM 0x11b000 (c.base.r 13 % 2^64)
  let b := a.setM 0x11b008 (c.base.r 14 % 2^64)
  let u := b.setM 0x11afe8 (c.bx % 2^64)
  let v := u.setM 0x11aff8 (c.r12 % 2^64)
  { c with
    base := v.setM 0x11b010 (c.r15 % 2^64), bx := 0x3fd, r12 := 0x3f8,
    r15 := c.si % 2^32, bp := 0x11afce }

/-- Final ten instructions of the fixed 64-bit resident projection. -/
theorem finish_trail {c : Core} (t : Text c.base.m.mem) (st d : Status) (i ax cx dx : Nat)
    (z f : Bool) (sp : c.sp = 0x11af90) :
    Trail st d 10 (point c 0x11e3f4 i ax cx dx z f)
      (point (spill c) 0x11e428 i ax 1 dx z f) := by
  obtain ⟨base, rsp, _, _, _, _, _, _, _, _, _, bx, r12, r15⟩ := c
  change rsp = _ at sp
  subst rsp
  change Text base.m.mem at t
  have a := t.spill (p := 0x11b000) (by decide) (by decide) (base.r 13 % 2^64)
  have b := a.spill (p := 0x11b008) (by decide) (by decide) (base.r 14 % 2^64)
  have u := b.spill (p := 0x11afe8) (by decide) (by decide) (bx % 2^64)
  have v := u.spill (p := 0x11aff8) (by decide) (by decide) (r12 % 2^64)
  have w := v.spill (p := 0x11b010) (by decide) (by decide) (r15 % 2^64)
  refine logStep (at_11e3f4 t) rfl (by decide) rfl rfl ?_
  refine logStep (at_11e3f9 a) rfl (by decide) rfl rfl ?_
  dsimp only [act, save, point]
  refine logStep (at_11e3fe b) rfl (by decide) rfl rfl ?_
  refine logStep (at_11e403 u) rfl (by decide) rfl trivial ?_
  dsimp only [act, save, point]
  refine logStep (at_11e408 u) rfl (by decide) rfl rfl ?_
  refine logStep (at_11e40d v) rfl (by decide) rfl trivial ?_
  dsimp only [act, save, point]
  refine logStep (at_11e413 v) rfl (by decide) rfl rfl ?_
  refine logStep (at_11e41b w) rfl (by decide) rfl trivial ?_
  dsimp only [act, save, point]
  refine logStep (at_11e41e w) rfl (by decide) rfl trivial ?_
  refine logStep (at_11e423 w) rfl (by decide) rfl trivial ?_
  rfl

theorem finish {c : Core} (t : Text c.base.m.mem) (st d : Status) (i ax cx dx : Nat)
    (z f : Bool) (sp : c.sp = 0x11af90) :
    run st d 10 (point c 0x11e3f4 i ax cx dx z f) =
      some (point (spill c) 0x11e428 i ax 1 dx z f) := by
  exact (finish_trail t st d i ax cx dx z f sp).run

#print axioms finish_trail
#print axioms finish

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
