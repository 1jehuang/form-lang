import FormLang.Architecture.ServicePlatformStep
import FormLang.Architecture.ServicePlatformStepWidth

/-! Lift one complete decoded procedure to live byte stepping. The caller
supplies the translated return address of the *same* pre-RET state. -/
namespace FormLang.Architecture.ServicePlatformStepBody
open Backend.X64 ServicePlatformInitPC ServicePlatformInitPrefix ServicePlatformStep
open ServicePlatformInitABI (back)

variable {ram base P x stop y n p t k i}

private theorem instruction (h : Covered ram base P x stop y n) (lo : 0x10050b ≤ base)
    (pre : XSteps P 0 x p t k) (f : fetchX P p = some i) :
    Safe ram (rip base P p) t ∧
    fetch (rip base P p) t = some (.inr (withRel (relAt P p.toNat i) i), blen i) := by
  obtain ⟨_,_,live,j,d,reads⟩ := h.at_cut _ _ _ pre
  have eq := Option.some.inj (d.fetch.symm.trans f)
  subst j
  have high := Nat.le_trans lo d.bounds.1
  have atPC : fetch (rip base P p) t = some (.inr (withRel (relAt P p.toNat i) i), blen i) := by
    rw [fetch, decodeWindow, ite_eq_right (by omega), ite_eq_left high, ServicePlatformStepWidth.decode d]
    rfl
  have range := h.range
  obtain ⟨_,_⟩ := d.bounds
  exact ⟨⟨live,by omega,_,_,atPC,d.size,ServicePlatformStepWidth.width i,reads⟩,atPC⟩

private theorem unchanged (d : Int) (i : XInstr) (x : XSt) : exec1 (withRel d i) x = exec1 i x := by
  cases i <;> rfl

private theorem body (h : Covered ram base P x stop y n) (lo : 0x10050b ≤ base)
    (pre : XSteps P 0 x p t k) {q z m} (tail : XSteps P p t q z m) :
    Path ram (rip base P p) t (rip base P q) z m := by
  induction tail generalizing k with
  | refl => exact .refl
  | @step p t i p' _ _ _ f a _ ih =>
    obtain ⟨safe,d⟩ := instruction h lo pre f
    refine .cons safe ?_ (ih (pre.trans (.one f a)))
    have next := ServicePlatformInitPC.successor base f a
    have e : lowered (rip base P p + blen i) t (withRel (relAt P p.toNat i) i) =
        some (rip base P p',exec1 i t) := by
      rw [lowered, Int.natCast_add, next]
      simp [unchanged]
    rw [step,d]
    exact e

theorem run {ra} (h : Covered ram base P x stop y n) (lo : 0x10050b ≤ base)
    (ret : Guest.RetAccess.destination y = some ra) : Path ram base x ra (back y) (n+1) := by
  have path := body h lo .refl h.path
  rw [show rip base P 0 = base by simp [rip,bpos]] at path
  obtain ⟨safe,d⟩ := instruction h lo h.path h.last
  refine path.trans (Steps.one safe ?_)
  rw [step,d]
  change popPC y = _
  rw [popPC,ret]; rfl

#print axioms run
end FormLang.Architecture.ServicePlatformStepBody
