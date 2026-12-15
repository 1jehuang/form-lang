import FormLang.Architecture.ServicePlatformStep
import FormLang.Architecture.ServicePlatformStepWidth

/-! Lift one complete decoded procedure to live byte stepping. The caller
supplies the translated return address of the *same* pre-RET state. -/
namespace FormLang.Architecture.ServicePlatformStepBody
open Backend.X64 ServicePlatformInitPC ServicePlatformInitPrefix ServicePlatformStep
open ServicePlatformInitABI (back)

variable {ram base P x stop y n p t k i}

private theorem decoded (lo : 0x10050b ≤ base)
    (d : ServicePlatformInitDecode.Instruction (ServicePlatformInitBytes.byte t) base P p i) :
    fetch (rip base P p) t = some (.inr (withRel (relAt P p.toNat i) i), blen i) := by
  have high := Nat.le_trans lo d.bounds.1
  rw [fetch, decodeWindow, ite_eq_right (by omega), ite_eq_left high, ServicePlatformStepWidth.decode d]
  rfl

private theorem instruction (h : Covered ram base P x stop y n) (lo : 0x10050b ≤ base)
    (pre : XSteps P 0 x p t k) (f : fetchX P p = some i) :
    Safe ram (rip base P p) t ∧
    fetch (rip base P p) t = some (.inr (withRel (relAt P p.toNat i) i), blen i) := by
  obtain ⟨_,_,live,j,d,reads⟩ := h.at_cut _ _ _ pre
  have eq := Option.some.inj (d.fetch.symm.trans f)
  subst j
  have atPC := decoded lo d
  have range := h.range
  obtain ⟨_,_⟩ := d.bounds
  exact ⟨⟨live,by omega,_,_,atPC,d.size,ServicePlatformStepWidth.width i,reads⟩,atPC⟩

private theorem unchanged (d : Int) (i : XInstr) (x : XSt) : exec1 (withRel d i) x = exec1 i x := by
  cases i <;> rfl

variable {C : Nat → XSt → Prop}

private theorem body (lo : 0x10050b ≤ base)
    (cuts : ∀ {p t k}, XSteps P 0 x p t k → C (rip base P p) t ∧
      ∃ i, ServicePlatformInitDecode.Instruction (ServicePlatformInitBytes.byte t) base P p i)
    (pre : XSteps P 0 x p t k) {q z m} (tail : XSteps P p t q z m) :
    Steps C (rip base P p) t (rip base P q) z m := by
  induction tail generalizing k with
  | refl => exact .refl
  | @step p t i p' _ _ _ f a _ ih =>
    obtain ⟨safe,j,inst⟩ := cuts pre
    have eq := Option.some.inj (inst.fetch.symm.trans f)
    subst j
    have d := decoded lo inst
    refine .cons safe ?_ (ih (pre.trans (.one f a)))
    have next := ServicePlatformInitPC.successor base f a
    have e : lowered (rip base P p + blen i) t (withRel (relAt P p.toNat i) i) =
        some (rip base P p',exec1 i t) := by
      rw [lowered, Int.natCast_add, next]
      simp [unchanged]
    rw [step,d]
    exact e

/-- Lift a lowered path with a caller-chosen observation at each live decode.
The endpoint need not execute a return. -/
theorem liftPath (lo : 0x10050b ≤ base) (path : XSteps P 0 x stop y n)
    (cuts : ∀ {p t k}, XSteps P 0 x p t k → C (rip base P p) t ∧
      ∃ i, ServicePlatformInitDecode.Instruction (ServicePlatformInitBytes.byte t) base P p i) :
    Steps C base x (rip base P stop) y n := by
  have lifted := body lo cuts .refl path
  rw [show rip base P 0 = base by simp [rip,bpos]] at lifted
  exact lifted

theorem run {ra} (h : Covered ram base P x stop y n) (lo : 0x10050b ≤ base)
    (ret : Guest.RetAccess.destination y = some ra) : Path ram base x ra (back y) (n+1) := by
  have path := liftPath (C := Safe ram) lo h.path (by
    intro p t k pre
    obtain ⟨_,_,_,i,d,_⟩ := h.at_cut _ _ _ pre
    exact ⟨(instruction h lo pre d.fetch).1,i,d⟩)
  obtain ⟨safe,d⟩ := instruction h lo h.path h.last
  refine path.trans (Steps.one safe ?_)
  rw [step,d]
  change popPC y = _
  rw [popPC,ret]; rfl

#print axioms liftPath
#print axioms run
end FormLang.Architecture.ServicePlatformStepBody
