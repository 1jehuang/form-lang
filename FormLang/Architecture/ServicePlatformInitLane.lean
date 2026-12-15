import FormLang.Architecture.ServicePlatformInitDecision
import FormLang.Architecture.ServicePlatformInitPrepare

/-! One startup launch. Each nested CALL consumes its actual caller, and each
success guard observes RAX on return. Counts cover the lowered bodies up to
(but excluding) RET. The outer wrapper is a projection, not an XSteps trace. -/
namespace FormLang.Architecture.ServicePlatformInitLane
open Backend.X64 Sys.KBootQuota Sys.KAdmission ServicePlatformInitABI ServicePlatformInitCode

structure Decision (b : ByteArray) (i : Bool) (op : Op) (pc : Nat) (x y : XSt)
    (m n : Mem) (k : Nat) : Prop where
  entry : Quota.Low.Entry (issue x i pc) m i
  path : ∃ v, Quota.Price.Run b i op (issue x i pc) v n 1 k ∧
    Guest.RetAccess.destination v = some pc ∧ y = back v
  ready : State y n
  frame : ServicePlatformInitABI.Frame x y
  guard : y.r 0 = 1
  bound : k ≤ 164

variable {b : ByteArray} {x y : XSt} {m n r : Mem} {i : Bool} {op : Op} {pc k : Nat}

theorem decision (ok : PairedImage.accept b) (s : State x m)
    (small : m (Sys.KBootQuota.saved i) < 2^64) (c : Call r i op m n 1) (pc : Nat) :
    ∃ y k, Decision b i op pc x y m n k := by
  have e := ServicePlatformInitDecision.enter s small pc
  obtain ⟨v,k,run,lim⟩ := Quota.Price.execute ok e c
  obtain ⟨_,_,_,_,post⟩ := id run
  obtain ⟨_,_,_,_,_,low⟩ := c
  obtain ⟨ret,ready,frame,flag⟩ := ServicePlatformInitDecision.leave s low post
  exact ⟨back v,k,e,⟨v,run,ret,rfl⟩,ready,frame,flag,lim⟩

/-- The same entry also controls *any* prefix, independently of its suffix. -/
theorem Decision.prefix_safe (d : Decision b i op pc x y m n k) {body p t j}
    (decoded : Quota.Low.Decoded b i op body)
    (path : XSteps (Quota.Low.text body) 0 (issue x i pc) p t j) :
    j ≤ 164 ∧ Dispatch.Low.Stable (issue x i pc) t ∧
      ∀ ins, fetchX (Quota.Low.text body) p = some ins →
        Quota.Access.Confined (issue x i pc) t i ins :=
  Quota.Access.prefix_safe decoded d.entry path

theorem Decision.attempt (d : Decision b i op pc x y m n k) {body p t j ins a w}
    (decoded : Quota.Low.Decoded b i op body)
    (path : XSteps (Quota.Low.text body) 0 (issue x i pc) p t j)
    (fetch : fetchX (Quota.Low.text body) p = some ins)
    (event : Quota.Access.attempt t ins = some (a,w)) :
    Quota.Access.Target (issue x i pc) i a w ∧
      X86.xlate t.m a w = (some a,t.m.tlb,0,t.m.mem) :=
  Quota.Access.every_attempt decoded d.entry path fetch event

structure Lane (b : ByteArray) (i : Bool) (x z : XSt) (m n : Mem) (k : Nat) : Prop where
  fuel : x.m.mem (8*(data i+2)) ≤ 256
  calls : ∃ y u a d, Decision b i .reserve (reservePC i) (prepare x i) y (setup m i) u a ∧
    Decision b i .dispatch (dispatchPC i) y z u n d ∧ k = a+d
  ready : State z n
  frame : ServicePlatformInitABI.Frame x z
  bound : k ≤ 328

theorem launch (ok : PairedImage.accept b) (s : State x m) (l : Launch r m i n) :
    ∃ z k, Lane b i x z m n k := by
  obtain ⟨valid,u,res,_,dis⟩ := l
  obtain ⟨prepared,frame,small⟩ := ServicePlatformInitPrepare.prepare_state s valid
  obtain ⟨y,a,left⟩ := decision ok prepared small res (reservePC i)
  obtain ⟨_,_,_,_,_,low⟩ := res
  have saved : u (Sys.KBootQuota.saved i) < 2^64 := by
    rw [low _ (by cases i <;> decide)]
    exact small
  obtain ⟨z,d,right⟩ := decision ok left.ready saved dis (dispatchPC i)
  exact ⟨z,a+d,by rw [s.gas]; exact valid,⟨y,u,a,d,left,right,rfl⟩,right.ready,
    (frame.trans left.frame).trans right.frame,Nat.add_le_add left.bound right.bound⟩

#print axioms decision
#print axioms Decision.prefix_safe
#print axioms Decision.attempt
#print axioms launch
end FormLang.Architecture.ServicePlatformInitLane
