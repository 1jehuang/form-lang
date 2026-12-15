import FormLang.Architecture.ServicePlatformFrontStep

namespace FormLang.Architecture.ServicePlatformFrontCall
open Backend.X64 ServicePlatformFrontStep
open ServicePlatformFrontSave (flags)

private theorem call_rax (x : XSt) (v ra : Nat) :
    BootCallSite.call (x.set 0 v) ra = (BootCallSite.call x ra).set 0 v := by
  have shadow (s : XSt) (a b : Nat) : (s.set 0 a).set 0 b = s.set 0 b := by
    have h : X86.upd (X86.upd s.m.reg 0 a) 0 b = X86.upd s.m.reg 0 b := by
      funext i
      by_cases e : i = 0 <;> simp [X86.upd, e]
    simp only [XSt.set, h]
  unfold BootCallSite.call
  rw [shadow, shadow]
  rfl

theorem call {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (y : XSt)
    (vec : y.m.mem (y.r RSP+120) = 129 ∨ y.m.mem (y.r RSP+120) = 128) :
    Path m ⟨flags ((y.set 3 (y.m.mem 0x101128)).set 0 y.m.cr3) false true,0x100282,0,[]⟩
      ⟨flags ((BootCallSite.call (y.set 3 (y.m.mem 0x101128)) 0x100295).set 0 y.m.cr3)
        false false,0x100383,0,[]⟩ 3 := by
  obtain ⟨_,_,_,_,_,_,_,c,j,k⟩ := ServicePlatformFrontDecode.tail txt
  refine .step c ?_
  let x := (y.set 3 (y.m.mem 0x101128)).set 0 y.m.cr3
  change Path m ⟨cmp (flags x false true) (y.m.mem (y.r RSP+120)) 32,0x100288,0,[]⟩ _ 2
  have eq : cmp (flags x false true) (y.m.mem (y.r RSP+120)) 32 = flags x false false := by
    rcases vec with h | h <;> rw [h] <;> rfl
  rw [eq, ← call_rax]
  exact .step j (.step k (.refl _))

#print axioms call
end FormLang.Architecture.ServicePlatformFrontCall
