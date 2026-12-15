import FormLang.Architecture.ServicePlatformFrontStep

namespace FormLang.Architecture.ServicePlatformFrontCheck
open Backend.X64 ServicePlatformFrontStep
open ServicePlatformFrontSave (flags)

private theorem equal (x : XSt) (a : Nat) : cmp x a a = flags x false true := by
  simp [cmp]

private theorem overwrite (x : XSt) (a b : Nat) : (x.set 0 a).set 0 b = x.set 0 b := by
  have h : X86.upd (X86.upd x.m.reg 0 a) 0 b = X86.upd x.m.reg 0 b := by
    funext i
    by_cases e : i = 0 <;> simp [X86.upd,e]
  simp only [XSt.set,h]

private theorem rootGuard {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m)
    (x : XSt) (a : Nat) (root : x.m.mem (x.r 3 + 8) = x.m.cr3) :
    Path m ⟨flags (x.set 0 a) false true,0x100275,0,[]⟩
      ⟨flags (x.set 0 x.m.cr3) false true,0x100282,0,[]⟩ 3 := by
  obtain ⟨_,_,_,_,load,check,branch,_⟩ := ServicePlatformFrontDecode.tail txt
  refine .step load ?_
  change Path m ⟨flags ((x.set 0 a).set 0 x.m.cr3) false true,0x100278,0,[]⟩ _ 2
  refine .step check ?_
  change Path m ⟨cmp (flags ((x.set 0 a).set 0 x.m.cr3) false true)
    x.m.cr3 (x.m.mem (x.r 3 + 8)),0x10027c,0,[]⟩ _ 1
  rw [overwrite,root,equal]
  exact .step branch (.refl _)

theorem checks {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (y : XSt)
    (sp : y.r RSP = y.m.mem 0x101128 + 0x3f50) (fit : y.r RSP < 2^64)
    (root : y.m.mem (y.m.mem 0x101128 + 8) = y.m.cr3) :
    Path m ⟨flags y false true,0x10025d,0,[]⟩
      ⟨flags ((y.set 3 (y.m.mem 0x101128)).set 0 y.m.cr3) false true,0x100282,0,[]⟩ 7 := by
  obtain ⟨cur,lea,stack,jne,_⟩ := ServicePlatformFrontDecode.tail txt
  let x := y.set 3 (y.m.mem 0x101128)
  let addr := (y.m.mem 0x101128 + 0x3f50) % 2^64
  refine .step cur ?_
  change Path m ⟨flags x false true,0x100265,0,[]⟩ _ 6
  refine .step lea ?_
  change Path m ⟨flags (x.set 0 addr) false true,0x10026c,0,[]⟩ _ 5
  refine .step stack ?_
  change Path m ⟨cmp (flags (x.set 0 addr) false true) (y.r RSP) addr,0x10026f,0,[]⟩ _ 4
  have ha : addr = y.r RSP := by unfold addr; rw [← sp, Nat.mod_eq_of_lt fit]
  rw [ha,equal]
  refine .step jne ?_
  change Path m ⟨flags (x.set 0 (y.r RSP)) false true,0x100275,0,[]⟩ _ 3
  exact rootGuard txt x (y.r RSP) root

#print axioms checks
end FormLang.Architecture.ServicePlatformFrontCheck
