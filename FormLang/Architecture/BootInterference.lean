import FormLang.Architecture.BootRestore
import FormLang.Backend.X64ResetLow

/-! Preservation of suspended paired contexts across finite supervisor work.
Every step is a completed native dispatcher or reset call, a fresh save of
the other job, or an explicitly disjoint word write. No assumption that all
possible kernel activity is represented by this relation. -/
namespace FormLang.Architecture.BootRestore
open Backend.X64 BootPair BootInterrupt
open Sys.KBootPages (Tenant)

private theorem reset_disjoint (t : Tenant) (j : Bool) (k : Nat) (hk : k < 22) :
    Scrub.Low.outside t (frame j+8*k) ∧
      ∀ i, i < 1024 → frame j+8*k ≠ 8*(Scrub.Low.first t+i) := by
  have sp : frame j+168 < Scrub.Low.stack t-48 ∨ Scrub.Low.stack t ≤ frame j := by
    cases t <;> cases j <;> decide
  have data : frame j+168 < 8*Scrub.Low.first t ∨ 8*(Scrub.Low.first t+1024) ≤ frame j := by
    cases t <;> cases j <;> decide
  unfold Scrub.Low.outside
  constructor
  · omega
  · intro i hi; omega

theorem reset_retains {t : Tenant} {x y : XSt} {n : Nat} (h : Scrub.Low.Call t x)
    (path : XSteps Scrub.reset 0 x 28 y n) (j : Bool) : Retained j x y := by
  obtain ⟨z,run,stop,r⟩ := Scrub.Low.wrapped h
  obtain ⟨rfl,_⟩ := ret_det stop path run
  intro k hk
  have sep := reset_disjoint t j k (by omega)
  exact r.frame _ sep.1 sep.2

theorem peer_save_retains {x : XSt} {i : Bool} (h : Incoming x i) :
    Retained (!i) x (save x) := by
  have sp : (cld x).r RSP = frame i + 120 := h.sp
  have hits (k) (hk : k < regs.length) : Dispatch.Low.Hit (cld x).m ((cld x).r RSP - 8*(k+1)) true := by
    rw [sp]
    change k < 15 at hk
    have hd := (operand_hits h).2.2 true (120 - 8*(k+1)) (by omega)
    rw [show frame i + 120 - 8*(k+1) = frame i + (120-8*(k+1)) by omega]
    exact hd
  obtain ⟨_,_,rest,_⟩ := Dispatch.Low.pushes regs (cld x) (by decide)
    (by rw [sp]; change 120 ≤ _; omega) hits
  intro k hk
  have sep : frame (!i)+168 < frame i ∨ frame i+120 ≤ frame (!i) := by cases i <;> decide
  apply rest
  rw [sp,show 8*regs.length = 120 by rfl]
  omega

/-- The caller supplies real native paths, not their memory postconditions.
The external write case uses a full eight-byte separation check. -/
inductive Interval (j : Bool) : XSt → XSt → Prop where
  | refl (x) : Interval j x x
  | dispatch {x z i keep n} : BootCallSite.Ready x i keep →
      XSteps Dispatch.program 0 (BootCallSite.issue BootCallSite.service x) 24 z n →
      Interval j x (BootCallSite.reload BootCallSite.service z)
  | reset {x y t n} : Scrub.Low.Call t x → XSteps Scrub.reset 0 x 28 y n → Interval j x y
  | savePeer {x} : Incoming x (!j) → Interval j x (save x)
  | write {x a v} : a+8 ≤ frame j ∨ frame j+176 ≤ a → Interval j x (x.setM a v)
  | registers {x y} : x.m.mem = y.m.mem → Interval j x y
  | trans {x y z} : Interval j x y → Interval j y z → Interval j x z

theorem Interval.retained {j x y} (h : Interval j x y) : Retained j x y := by
  induction h with
  | refl => exact fun _ _ => rfl
  | dispatch ready path => exact dispatch_retains ready path _
  | reset h path => exact reset_retains h path _
  | savePeer h => simpa only [Bool.not_not] using peer_save_retains h
  | write sep => intro k hk; exact ite_eq_right (by omega)
  | registers eq => exact fun _ _ => congrFun eq.symm _
  | trans _ _ first last => exact fun k hk => (last k hk).trans (first k hk)

/-- Real gate delivery and eventual context return across any finite interval
in this closed set. No frame equality is assumed. -/
theorem interrupted {b : ByteArray} (cert : PairedImage.accept b = true) (u : Sys.X86Trap.St)
    (g : BootGate.Gate) (gf : Nat → Nat) (cs : u.cs = 0x23) (ip : Sys.X86Trap.canonical u.rip) :
    let s := BootImageEntry.prepare b
    ∃ r x, BootTSS.launch b = some r ∧
      BootIDT.invoke b (BootGate.vector g) (BootIDT.userInt g) s false (BootTSS.setStack r u) gf = some x ∧
      ∀ z, Interval false (save x) z → ∀ scratch,
      ∃ v, execute b (view z false scratch) = some v ∧ (∀ j ∈ regs, v.gpr j = u.gpr j) ∧
        v.rip = u.rip ∧ v.cs = u.cs ∧ v.rflags = u.rflags ∧ v.rsp = u.rsp ∧ v.ss = u.ss ∧ Sys.X86Trap.cpl v = 3 := by
  obtain ⟨r,x,launch,invoke,rest⟩ := roundtrip cert u g gf cs ip
  exact ⟨r,x,launch,invoke,fun z interval => rest z interval.retained⟩

end FormLang.Architecture.BootRestore
