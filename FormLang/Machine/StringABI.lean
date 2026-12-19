import FormLang.Machine.RepCall
import FormLang.Machine.Observable

namespace FormLang.Machine.StringABI
open Proc RawMemory RawMemory.Helper RepCall

def Inputs (t u : CPU) (h : Helper) : Prop :=
  t.f = u.f ∧ ∀ r ∈ args.take (symbol h).2, t.r r = u.r r

variable {t u : CPU} {h : Helper}

theorem frame_eq (a : Inputs t u h) : (body t h).f = (body u h).f := by
  cases h <;> try exact a.1
  all_goals simp [Inputs,args,symbol] at a <;>
    simp [body,stores,fill,CPU.set,a.1,a.2.1,a.2.2] <;>
    rw [a.2.2.1,a.2.2.2]

theorem safe_iff (a : Inputs t u h) : Safe t h ↔ Safe u h := by
  cases h <;> simp [Inputs,args,symbol] at a <;>
    simp [Safe,Away,a.1,a.2.1,a.2.2] <;> rw [a.2.2.2]

theorem copy_ax (t : CPU) : (body t kCopy).r .ax = t.r .ax := rfl

/-- Zero iterations leave the incoming ZF live at the conditional jump. -/
theorem prefix_zero (t : CPU) (z : (t.r .si).toNat = 0) :
    (body t kPrefix).r .ax = t.r .si - (if t.zf then 0 else 1) := by
  simp [body,CPU.set,CPU.flags,scanCPU,z,scas]

theorem ax_eq (a : Inputs t u h) (writes : h ≠ kCopy)
    (flags : h = kPrefix → (t.r .si).toNat = 0 → t.zf = u.zf) :
    (body t h).r .ax = (body u h).r .ax := by
  cases h <;> simp [Inputs,args,symbol] at a
  · exact False.elim (writes rfl)
  · rfl
  · exact congrArg (fun w : Word => w.toUInt32.toUInt64) a.2.2.1
  · rcases a with ⟨f,d,s,x⟩
    cases e : (t.r .si).toNat with
    | zero => rw [prefix_zero t e,prefix_zero u (by rw [← s,e]),flags rfl e,s]
    | succ n => simp [body,CPU.set,CPU.flags,scanCPU,f,d,← s,x,e,scas]
  · simp [body,CPU.set,a.1,a.2.1,a.2.2]
  · exact a.2.2.1

/-- Even identical registers cannot determine a zero-length prefix result. -/
theorem prefix_counterexample (t : CPU) (z : t.r .si = 0) :
    Inputs {t with zf := true} {t with zf := false} kPrefix ∧
    (body {t with zf := true} kPrefix).r .ax ≠
      (body {t with zf := false} kPrefix).r .ax := by
  refine ⟨⟨rfl,fun _ _ => rfl⟩,?_⟩
  rw [prefix_zero _ (by simp [z]),prefix_zero _ (by simp [z])]
  simp only [z]
  change (0 : Word) ≠ 0 - 1
  decide

theorem coupled (f : Array UInt8) (c : Bool) (ok : RawMemory.check f c = true)
    (mem : h ∈ helpers c) (a : Inputs t u h) (sep : Safe t h) :
    ∃ pc v w, RawMemory.run f c false (entry c h) t h = some (pc,v) ∧
      RawMemory.run f c false (entry c h) u h = some (pc,w) ∧ v.f = w.f ∧
      (h ≠ kCopy → (h = kPrefix → (t.r .si).toNat = 0 → t.zf = u.zf) →
        v.r .ax = w.r .ax) := by
  rw [checked f c ok h mem t sep,checked f c ok h mem u ((safe_iff a).mp sep)]
  refine ⟨_,_,popped (body u h) (u.f.sp + 8),rfl,?_,?_,ax_eq a⟩
  · rw [a.1]
  · simp only [popped,frame_eq a,a.1]

end FormLang.Machine.StringABI
