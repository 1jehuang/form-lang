import FormLang.Architecture.ServicePlatformSettleCode
import FormLang.Architecture.ServicePlatformSettleLeave
import FormLang.Architecture.ServicePlatformSettleRun
import FormLang.Architecture.ServicePlatformSettlePrefix

/-! The checked ABI calls fetch their bodies from the current words. Both
    the allowed finish and the denied stale reserve return via the pushed PC. -/
namespace FormLang.Architecture.ServicePlatformSettleDecision
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePlatformSettleABI BootByteWalk Sys.KAdmission
open ServicePlatformSettleStep (atPC)
open ServicePlatformInitBytes (byte)
open BootSerialReturn (S)

def Text (ram : Bytes) (x : XSt) := ∀ j, 0x117000 ≤ j → j < 0x117c39 → byte x j = ram j

variable {initial ram : Bytes} {x y : XSt} {i : Bool} {pc : Nat} {m n r : Mem}

theorem text (h : Text ram x) (f : Frame i x y) : Text ram y := by
  intro j lo hi
  refine Eq.trans ?_ (h j lo hi)
  have sep : slot i + 8 ≤ 0x117000 := by cases i <;> decide
  rw [byte,byte,f _ (by omega) (.inr (by omega))]

private theorem pushFrame (s : State i x m) (pc : Nat) : Frame i x (issue i x pc) := by
  intro a _ off
  rw [(ServicePlatformSettleEnter.pushed s pc).2.2.1,X86.upd,ite_eq_right (by omega)]

structure Returned (i : Bool) (op : Op) (pc : Nat) (x y : XSt)
    (m n : Mem) (bit k : Nat) : Prop where
  entry : Quota.Low.Entry (issue i x pc) m i
  path : ∃ v, Quota.Price.Run staged i op (issue i x pc) v n bit k ∧
    Guest.RetAccess.destination v = some pc ∧ y = ServicePlatformInitABI.back v
  live : ServicePlatformStep.Steps (fun a _ => 0x117000 ≤ a ∧ a < 0x118000)
    (0xff000 + Sys.KBootQuota.offset i op) (issue i x pc) pc y (k+1)
  state : State i y n
  frame : Frame i x y
  flag : y.r 0 = bit
  stable : Dispatch.Low.Stable x y
  job : y.r 3 = x.r 3
  df : y.df = x.df
  bound : k ≤ 164

variable {op : Op} {k bit : Nat}

theorem decision (h : ServicePlatform.Handoff initial ram) (txt : Text ram x)
    (s : State i x m) (c : Sys.KBootQuota.Call r i op m n bit) (hop : op ≠ .dispatch) (pc : Nat) :
    ∃ y k, Returned i op pc x y m n bit k := by
  have ent := ServicePlatformSettleEnter.enter s pc
  obtain ⟨sp,regs,_,_⟩ := ServicePlatformSettleEnter.pushed s pc
  have code : ServicePlatformSettleNative.Code (byte (issue i x pc)) i op :=
    ServicePlatformSettleCode.code h (text txt (pushFrame s pc)) hop
  obtain ⟨v,k,run,lim⟩ := Quota.Price.execute staged_paired ent c
  obtain ⟨_,_,path,_,post⟩ := id run
  obtain ⟨_,_,_,_,_,low⟩ := c
  obtain ⟨dest,out,frame,flag,stable⟩ := ServicePlatformSettleLeave.leave s low post
  refine ⟨_,k,ent,⟨v,run,dest,rfl⟩,ServicePlatformSettleNative.bounded ent sp run dest code hop,
    out,frame,flag,stable,?_,?_,lim⟩
  · change v.r 3 = x.r 3
    rw [post.restored 3 (by decide),regs 3 (by decide)]
    rfl
  · change v.df = _
    rw [path.df]
    unfold issue ServicePlatformInitABI.issue BootCallSite.call
    rw [set_df,exec1_df]
    rfl

theorem Returned.run (a : Returned i op pc x y m n bit k)
    (lsr : Nat → Nat) (b : Bytes) (t : S) :
    ServicePlatformSettleRun.run lsr b (k+1)
      (atPC t (issue i x pc) (0xff000 + Sys.KBootQuota.offset i op)) = some (atPC t y pc) :=
  ServicePlatformSettleRun.native lsr b t a.live

#print axioms text
#print axioms decision
#print axioms Returned.run
end FormLang.Architecture.ServicePlatformSettleDecision
