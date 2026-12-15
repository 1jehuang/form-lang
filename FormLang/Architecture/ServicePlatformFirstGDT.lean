import FormLang.Architecture.BootIret
import FormLang.Architecture.ServicePlatformRun

/-! First user return through the staged GDT in a preserved physical view. -/
namespace FormLang.Architecture.ServicePlatformFirstGDT
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

def fields (u : Sys.X86Trap.St) : BootIret.Fields :=
  ⟨u.rip, u.cs, u.rflags, 8*u.rsp, u.ss⟩

structure Allowed (m : Bytes) (u : Sys.X86Trap.St) : Prop where
  gdtr : word m 0x1010a8 % 2^48 = 0x1010700037
  data : word m 0x101088 = 0x00cff2000000ffff
  code : word m 0x101090 = 0x00affa000000ffff
  check : BootIret.iretCheck (fun i => word m (0x101070+8*i))
    (word m 0x1010a8 % 65536) 0 (fields u) = true
  outcome : BootIret.iretOutcome (fields u) = (3,1,0)

private theorem allowedOfCanonical {initial ram m} {u : Sys.X86Trap.St} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, 0x101070 ≤ a →
      (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) → word m a = word ram a)
    (pc : BootIret.canonB u.rip = true) (cs : u.cs = 0x23) (flags : u.rflags = 0x202)
    (sp : 8*u.rsp = 0x205000) (ss : u.ss = 0x1b) : Allowed m u := by
  have read (a : Nat) (lo : 0x101070 ≤ a) (hi : a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) :
      word m a = Sys.KBootPages.le staged (8192+(a-0x101000)) 8 := by
    have eq := ServiceLoader.cold staged_receipt ram a (by omega) (by omega)
    rw [ServicePlatform.reload h] at eq
    exact (same a lo hi).trans eq
  have gdtr : word m 0x1010a8 % 2^48 = 0x1010700037 := by
    rw [read _ (by decide) (by decide), stagedView.le]; decide +kernel
  have data : word m 0x101088 = 0x00cff2000000ffff := by
    rw [read _ (by decide) (by decide), stagedView.le]; decide +kernel
  have code : word m 0x101090 = 0x00affa000000ffff := by
    rw [read _ (by decide) (by decide), stagedView.le]; decide +kernel
  have limit : word m 0x1010a8 % 65536 = 55 := by
    rw [← Nat.mod_mod_of_dvd _ (show 65536 ∣ 2^48 by decide), gdtr]
  refine ⟨gdtr, data, code, ?_, ?_⟩
  · simp only [BootIret.iretCheck, fields, pc, cs, flags, sp, ss,
      limit, BootIret.segOk, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, data, code]
    decide
  · simp only [BootIret.iretOutcome, fields, cs, flags]
    decide

theorem allowed {initial ram m u} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, 0x101070 ≤ a →
      (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) → word m a = word ram a)
    (init : ServiceStart.Initial false u) : Allowed m u := by
  exact allowedOfCanonical h same (by rw [init.pc]; decide) init.cs init.flags init.sp init.ss

theorem returned_at (i : Bool) {initial ram m u} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, 0x101070 ≤ a →
      (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) → word m a = word ram a)
    (init : ServiceStart.Initial i {u with rip := 0x200000})
    (pc : u.rip = 0x200002) : Allowed m u :=
  allowedOfCanonical h same (by rw [pc]; decide) init.cs init.flags init.sp init.ss

theorem returned {initial ram m u} (h : ServicePlatform.Handoff initial ram)
    (same : ∀ a, 0x101070 ≤ a →
      (a+8 ≤ 0x1010b0 ∧ (a+8 ≤ 0x10109a ∨ 0x1010a0 ≤ a)) → word m a = word ram a)
    (init : ServiceStart.Initial false {u with rip := 0x200000})
    (pc : u.rip = 0x200002) : Allowed m u := returned_at false h same init pc

#print axioms returned_at

end FormLang.Architecture.ServicePlatformFirstGDT
