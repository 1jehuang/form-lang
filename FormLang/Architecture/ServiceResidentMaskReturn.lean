import FormLang.Architecture.ServiceResidentMaskShape

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

variable {st d : Status} {c : Core} {i cx : Nat}

theorem clear (t : Text c.base.m.mem) : At st d 2 c 0x11e48b i cx c 0x11e450 i 0 := by
  intro ax dx z f
  refine ⟨ax, dx, true, f, ?_⟩
  refine logStep (at_11e48b t) rfl (by decide) rfl trivial ?_
  exact logStep (at_11e48d t) rfl (by decide) rfl trivial rfl

private theorem reload {a b : Nat} (h : a = b % W64) : a % 2^64 = b % W64 := by
  subst a
  exact Nat.mod_mod _ _

theorem ret_code {x : XSt} {ax dx cx : Nat} {z f : Bool} (t : Text c.base.m.mem)
    (sp : c.sp = 0x11af90) (saved : Prologue.Saved x c.base) :
    ∃ v, Trail st d 9 (point c 0x11e450 i ax cx dx z f) v ∧
      v.pc = 0x1003da ∧ v.sp = 0x11b020 ∧ v.ax = cx % 2^32 ∧ v.base.m.mem = c.base.m.mem ∧
      v.reads = i ∧ v.rx = c.rx ∧ v.sent = c.sent ∧ ServiceResident.Callee x (machine v) := by
  obtain ⟨base, p, di, bp, si, r8, r9, r10, r11, rx, sent, bx, r12, r15⟩ := c
  change p = 0x11af90 at sp
  subst p
  refine ⟨_,
    logStep (at_11e450 t) rfl (by decide) rfl rfl <|
    logStep (at_11e455 t) rfl (by decide) rfl rfl <|
    logStep (at_11e45a t) rfl (by decide) rfl trivial <|
    logStep (at_11e45c t) rfl (by decide) rfl rfl <|
    logStep (at_11e461 t) rfl (by decide) rfl rfl <|
    logStep (at_11e466 t) rfl (by decide) rfl rfl <|
    logStep (at_11e46b t) rfl (by decide) rfl rfl <|
    logStep (at_11e473 t) rfl (by decide) rfl trivial <|
    logStep (at_11e47a t) rfl (by decide) rfl rfl rfl, ?_⟩
  exact ⟨congrArg (· % 2^64) saved.ra, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, reload saved.rbx, reload saved.rbp, reload saved.r12, reload saved.r13,
      reload saved.r14, reload saved.r15⟩

theorem ret {x : XSt} {ax dx : Nat} {z f : Bool} (t : Text c.base.m.mem)
    (sp : c.sp = 0x11af90) (saved : Prologue.Saved x c.base) :
    ∃ v, Trail st d 9 (point c 0x11e450 i ax 0 dx z f) v ∧
      v.pc = 0x1003da ∧ v.sp = 0x11b020 ∧ v.ax = 0 ∧ v.base.m.mem = c.base.m.mem ∧
      v.reads = i ∧ v.rx = c.rx ∧ v.sent = c.sent ∧ ServiceResident.Callee x (machine v) := by
  exact ret_code (cx := 0) t sp saved

#print axioms clear
#print axioms ret_code
#print axioms ret

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
