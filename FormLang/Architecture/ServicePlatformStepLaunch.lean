import FormLang.Architecture.ServicePlatformStepBody
import FormLang.Architecture.ServicePlatformStepCuts
import FormLang.Architecture.ServicePlatformWrapArgs
import FormLang.Architecture.ServicePlatformWrapEnds
import FormLang.Architecture.ServicePlatformWrapPrepare
import FormLang.Architecture.ServicePlatformWrapResult

/-! Connected start_service path. Instructions are decoded from the current
machine at each step, including all caller branches, CALLs and RETs. The
initial state is still the warmed supervisor projection. See ServicePlatformStep
for the absolute data operand, flag and fetch conventions. -/
namespace FormLang.Architecture.ServicePlatformStepLaunch
open Backend.X64 BootByteWalk Sys.KBootQuota
open ServicePlatformInitABI ServicePlatformInitCode ServicePlatformInitInput
open ServicePlatformInitPrefix ServicePlatformInitReturn ServicePlatformStep

variable {initial ram : Bytes} {x z : XSt} {b : ByteArray} {m n : Sys.KAdmission.Mem}
  {i : Bool} {k : Nat}

private theorem afterTest (live : Intact ram x) : Intact ram (tested x) :=
  ⟨live.frame,live.wrapper,live.reads⟩

private theorem invoke {op pc} (c : Routine ram b i op pc x z m n k) :
    Path ram (0xff000 + offset i op) (issue x i pc) pc z (k+1) := by
  obtain ⟨_,v,_,_,_,ret,rfl,body⟩ := c
  exact ServicePlatformStepBody.run body (by cases i <;> cases op <;> decide) ret

/-- The last decision returns via CMP/JNE. Its flags carry into the next
phase, even though the next comparison or stack adjustment overwrites them. -/
private theorem lane (h : ServicePlatform.Handoff initial ram)
    (calls : TenantCalls ram b i x z m n k) (fuel : x.m.mem (8*(data i+2)) ≤ 256)
    {start : XSt} (atEntry : start = x ∨ start = tested x) :
    Path ram (reservePC i - 75) start (dispatchPC i + 10) (tested z) (k+21) ∧
      Intact ram (tested z) := by
  obtain ⟨live,pre,_,y,u,a,d,left,mid,_,right,last,_,count⟩ := calls
  have beginPath : Path ram (reservePC i - 75) start (reservePC i - 20) (prepare x i) 7 := by
    rcases atEntry with rfl|rfl
    · exact ServicePlatformWrapPrepare.run h live fuel
    · exact ServicePlatformWrapPrepare.run (i := i) h (afterTest live) fuel
  have args := ServicePlatformWrapArgs.reserve pre i
  have reserve := ServicePlatformWrapResult.reserve mid left.1.guard i
  rw [show reservePC i + 10 = dispatchPC i - 20 by cases i <;> decide] at reserve
  have again := ServicePlatformWrapArgs.dispatch (afterTest mid) i
  have dispatch := ServicePlatformWrapResult.dispatch last right.1.guard i
  have first := ((beginPath.trans args).trans (invoke left)).trans reserve
  have second := (again.trans (invoke (x := y) right)).trans dispatch
  refine ⟨?_,afterTest last⟩
  rw [show k + 21 = 7 + 4 + (a+1) + 2 + (4 + (d+1) + 2) by omega]
  exact first.trans second

/-- Four entry instructions, two 19-instruction lanes, two exit instructions,
and five callee returns extend the existing lowered cost by exactly 49. -/
theorem run {pad r} (h : ServicePlatform.Handoff initial ram)
    (l : ServicePlatformLaunch.Run ram (ServicePlatformSnapshot.image ram pad) r z k) :
    Path ram 0x10040d (input ram) 0x10011b z (k+49) := by
  have c := coverage h l
  obtain ⟨y,v,p,w,u,n,a,d,t,e,rfl,cost,reset,left,right⟩ := c.path
  have entry := ServicePlatformWrapEnds.enter c.initial l.warm.sp
  have init := entry.trans (ServicePlatformStepBody.run reset (by decide) t.destination)
  obtain ⟨first,_⟩ := lane h left t.first.fuel (.inl rfl)
  obtain ⟨second,last⟩ := lane h right t.second.fuel (.inr rfl)
  have endp : Ended ram (tested p) :=
    ⟨e.target,e.sp,e.ready,e.slots,e.retained,e.mem⟩
  have leave := ServicePlatformWrapEnds.leave last t.second.ready.sp endp
  rw [show k + 49 = 4 + (173+1) + (a+21) + (d+21) + 2 by omega]
  exact ((init.trans first).trans second).trans leave

#print axioms run
end FormLang.Architecture.ServicePlatformStepLaunch
