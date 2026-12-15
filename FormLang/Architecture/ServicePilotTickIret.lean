import FormLang.Architecture.ServicePilotTickRestore

/-! Projected return checks against the image GDT, not hardware execution. -/
namespace FormLang.Architecture.ServicePilotTickIret
open Backend.X64 ServicePilotIretFields
open Sys.X86Trap (St canonical)
open ServicePilotRetirement (flags)

structure Allowed (v : St) : Prop where
  inv : ServicePilotAcceptStep.Inv v
  check : iretCheck gdt gdtLimit 0 ⟨v.rip, v.cs, v.rflags, 8 * v.rsp, v.ss⟩ = true
  outcome : iretOutcome ⟨v.rip, v.cs, v.rflags, 8 * v.rsp, v.ss⟩ = (3, 1, 0)

private theorem segments (y : XSt) : segOk gdt gdtLimit 0 0x23 0x1b (flags y) = true := by
  have bits : (flags y >>> 17) % 2 = 0 ∧ (flags y >>> 1) % 2 = 1 := by
    unfold flags
    cases y.cf <;> cases y.zf <;> cases y.df <;> decide
  unfold segOk
  rw [bits.1, bits.2]
  exact segOk_pilot

theorem check {mem : BootByteWalk.Bytes} {u scratch v : St} {y post : XSt} {pc credit : Nat}
    (p : ServicePilotPrefixTimer.IRQReady mem u y pc credit)
    (r : ServicePilotTickRestore.Restored y pc post scratch v) : Allowed v := by
  constructor
  · refine ⟨r.cpl, ?_⟩
    unfold ServicePilotTimerDeliver.ifSet
    rw [r.rflags]
    exact p.inv.2
  · have ip : canonical pc := Or.inl (Nat.lt_trans p.code.2 (by decide))
    have sp : canonical (y.r RSP) := Or.inl (Nat.lt_of_le_of_lt p.stack.2 (by decide))
    simp only [r.rip, r.cs, r.rflags, r.rsp, r.ss, iretCheck, segments,
      (canonB_iff _).mpr ip, (canonB_iff _).mpr sp, Bool.true_and]
  · simp only [iretOutcome, r.cs, r.rflags, flags]
    cases y.cf <;> cases y.zf <;> cases y.df <;> decide

theorem allowed {mem : BootByteWalk.Bytes} {u scratch v : St} {y post : XSt} {pc k credit : Nat}
    (p : ServicePilotPrefixTimer.Prefix mem u y pc k credit)
    (r : ServicePilotTickRestore.Restored y pc post scratch v) : Allowed v :=
  check p.irq r

#print axioms check
#print axioms allowed
end FormLang.Architecture.ServicePilotTickIret
