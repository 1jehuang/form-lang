import FormLang.Architecture.ServicePlatformStepBody
import FormLang.Architecture.ServicePlatformSettleABI

/-! Live instruction fetch for settlement. Only the selected procedure's
bytes are required, not the unused tail of any decoder window. -/
namespace FormLang.Architecture.ServicePlatformSettleNative
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePlatformStep ServicePlatformInitBytes ServicePlatformInitPC
open ServicePlatformSettleABI (slot)

def Code (m : BootByteWalk.Bytes) (i : Bool) (op : Sys.KAdmission.Op) : Prop :=
  ∀ {body}, Quota.Low.Decoded staged i op body →
    let a := Sys.KBootQuota.offset i op
    let n := bpos (Quota.Low.text body) (Quota.Low.text body).length
    ServiceLoader.block m (0xff000+a) n = (staged.extract a (a+n)).data.toList

variable {m i op x v n bit k pc}

private theorem retained {body p t j}
    (entry : Quota.Low.Entry x m i) (sp : x.r RSP = slot i)
    (txt : Code (byte x) i op) (d : Quota.Low.Decoded staged i op body)
    (pre : XSteps (Quota.Low.text body) 0 x p t j) :
    let P := Quota.Low.text body
    encFrom P 0 P = .ok (ServiceLoader.block (byte t) (0xff000+Sys.KBootQuota.offset i op)
      (bpos P P.length)) := by
  dsimp only
  rw [(ServicePlatformQuotaExtent.encoded staged_paired d).1, ← txt d]
  apply congrArg Except.ok
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext a
  have bounds := ServicePlatformQuotaExtent.extent staged_paired d
  dsimp only at bounds
  unfold byte
  rw [ServicePlatformQuotaFrame.prefix_frame d entry pre]
  · have range : 0x101000 ≤ slot i ∧ slot i ≤ 0x117000 := by cases i <;> decide
    unfold Quota.Low.Outside
    rw [sp]
    omega
  · intro l _ _
    have lo : 0x80000 ≤ Sys.KBootQuota.addr i := by cases i <;> decide
    omega

private theorem lift {C : Nat → XSt → Prop}
    (entry : Quota.Low.Entry x m i) (sp : x.r RSP = slot i)
    (run : Quota.Price.Run staged i op x v n bit k)
    (dest : Guest.RetAccess.destination v = some pc) (txt : Code (byte x) i op)
    (obs : ∀ a t, 0xff000 + Sys.KBootQuota.offset i op ≤ a → a < 0x118000 → C a t) :
    Steps C (0xff000 + Sys.KBootQuota.offset i op) x pc (ServicePlatformInitABI.back v) (k+1) := by
  obtain ⟨body,d,path,last,_⟩ := run
  have lo : 0x10050b ≤ 0xff000 + Sys.KBootQuota.offset i op := by cases i <;> cases op <;> decide
  have ok := (ServicePlatformQuotaExtent.encoded staged_paired d).2
  have bounds := ServicePlatformQuotaExtent.extent staged_paired d
  dsimp only at bounds
  have cut {p t j ins} (pre : XSteps (Quota.Low.text body) 0 x p t j)
      (f : fetchX (Quota.Low.text body) p = some ins) :
      C (rip (0xff000 + Sys.KBootQuota.offset i op) (Quota.Low.text body) p) t ∧
      ServicePlatformInitDecode.Instruction (byte t) (0xff000 + Sys.KBootQuota.offset i op)
        (Quota.Low.text body) p ins := by
    have atPC := ServicePlatformInitDecode.instruction (retained entry sp txt d pre) ok f
    obtain ⟨lower,upper⟩ := atPC.bounds
    exact ⟨obs _ _ lower (by omega),atPC⟩
  have lifted := ServicePlatformStepBody.liftPath (C := C) lo path (by
    intro p t j pre
    obtain ⟨_,_,ins,f⟩ := ServicePlatformLaunch.before_ret path last pre
    obtain ⟨h,inst⟩ := cut pre f
    exact ⟨h,ins,inst⟩)
  obtain ⟨h,ret⟩ := cut path last
  have high := Nat.le_trans lo ret.bounds.1
  refine lifted.trans (Steps.one h ?_)
  rw [step, fetch, decodeWindow, ite_eq_right (by omega), ite_eq_left high,
    ServicePlatformStepWidth.decode ret]
  change popPC v = _
  rw [popPC,dest]
  rfl

theorem trace
    (entry : Quota.Low.Entry x m i) (sp : x.r RSP = slot i)
    (run : Quota.Price.Run staged i op x v n bit k)
    (dest : Guest.RetAccess.destination v = some pc) (txt : Code (byte x) i op) :
    ServicePlatformStep.Trace (0xff000 + Sys.KBootQuota.offset i op) x pc (ServicePlatformInitABI.back v) (k+1) :=
  lift entry sp run dest txt (fun _ _ _ _ => trivial)

theorem bounded
    (entry : Quota.Low.Entry x m i) (sp : x.r RSP = slot i)
    (run : Quota.Price.Run staged i op x v n bit k)
    (dest : Guest.RetAccess.destination v = some pc) (txt : Code (byte x) i op)
    (hop : op ≠ .dispatch) :
    Steps (fun a _ => 0x117000 ≤ a ∧ a < 0x118000)
      (0xff000 + Sys.KBootQuota.offset i op) x pc (ServicePlatformInitABI.back v) (k+1) := by
  apply lift entry sp run dest txt
  have lo : 0x18000 ≤ Sys.KBootQuota.offset i op := by
    cases i <;> cases op <;> first | contradiction | decide
  intro a t h u
  exact ⟨by omega,u⟩

#print axioms trace
#print axioms bounded
end FormLang.Architecture.ServicePlatformSettleNative
