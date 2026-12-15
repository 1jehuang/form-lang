import FormLang.Architecture.ServicePlatformSettleStep

namespace FormLang.Architecture.ServicePlatformSettleOuter
open ServicePlatformSettleStep Backend.X64 ServicePlatformSettleABI
open BootSerialReturn (S)

def restored (i : Bool) (x : XSt) :=
  ServicePlatformInitABI.flags (x.set RSP (slot i + 16)) false false

def result (i : Bool) (x : XSt) := ServicePlatformInitABI.back (restored i x)

theorem stack (i : Bool) (x : XSt) : (result i x).r RSP = slot i + 24 := by rfl

theorem leave {m : BootByteWalk.Bytes} {i} {x : XSt} {n}
    (txt : ServicePlatformYieldText.Text m) (s : State i x n) (bit : x.r 0 = 0)
    (outer : x.m.mem (x.r RSP + 8) = 0x100307) (t : S) :
    Path m (atPC t x (stalePC i)) (atPC t (result i x) 0x100307) (if i then 4 else 5) ∧
    Guest.RetAccess.destination (restored i x) = some 0x100307 := by
  rw [s.sp] at outer
  change x.m.mem (slot i + 16) = _ at outer
  have tailPath : Path m (atPC t (ServicePlatformInitABI.flags x false true) 0x100638)
      (atPC t (result i x) 0x100307) 2 := by
    obtain ⟨add,ret⟩ := ServicePlatformSettleDecode.leave txt
    refine .step add ?_
    have adjust : act .add 4 (atPC t (ServicePlatformInitABI.flags x false true) 0x100638) =
        atPC t (restored i x) 0x10063c := by
      have sp : (ServicePlatformInitABI.flags x false true).r RSP = slot i + 8 := s.sp
      simp only [act, atPC, sp]
      cases i <;> rfl
    rw [adjust]
    refine .step ret ?_
    change Path m (atPC t (result i x) (x.m.mem (slot i + 16))) _ 0
    rw [outer]
    exact .refl _
  constructor
  · have test : act .test 3 (atPC t x (stalePC i)) =
        atPC t (ServicePlatformInitABI.flags x false true) (stalePC i + 3) := by
      simp [act, atPC, bit]
    cases i with
    | false =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c⟩ := ServicePlatformSettleDecode.left txt
      refine .step a ?_
      rw [test]
      exact .step b (.step c tailPath)
    | true =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,b⟩ := ServicePlatformSettleDecode.right txt
      refine .step a ?_
      rw [test]
      exact .step b tailPath
  · have hit : Dispatch.Low.Hit (restored i x).m ((restored i x).r RSP) false :=
      s.all (slot i + 16) (by cases i <;> decide) false
    rw [Guest.RetAccess.destination, Dispatch.Low.translate hit]
    exact congrArg some outer

#print axioms leave
#print axioms stack
end FormLang.Architecture.ServicePlatformSettleOuter
