import FormLang.Architecture.ServicePlatformSettleStart
import FormLang.Architecture.ServicePlatformSettleNative

namespace FormLang.Architecture.ServicePlatformSettleCode
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired
open ServicePlatformInitBytes (byte readback)
open ServicePlatformInitABI (back)

/-- The second ELF text span is above both wrapper and reset stacks. -/
theorem text {initial ram lsr m x t n i y} (h : ServicePlatform.Handoff initial ram)
    (tr : ServicePlatformSettleStart.Trace lsr m x t n i y)
    (keep : ∀ j, 0x117000 ≤ j → j < 0x117c39 → m j = ram j) :
    ∀ j, 0x117000 ≤ j → j < 0x117c39 → byte (back y) j = ram j := by
  clear h -- Preservation is independent of the original loader contents.
  intro j lo hi
  refine Eq.trans ?_ (keep j lo hi)
  apply readback
  have above : 0x117000 ≤ j - j % 8 := by omega
  have r := tr.reset
  have frame := (Scrub.Low.Access.call r.call r.path).2.1
  refine (frame _ ?_).trans ((r.ready.rest _ (.inr (Nat.le_trans ?_ above))).trans
    (congrFun r.mem _))
  · intro used
    exact Nat.not_lt.mpr above (Nat.lt_of_lt_of_le (Scrub.Low.Access.isolated used).2.2
      (by cases i <;> decide))
  · cases i <;> decide

/-- Non-dispatch procedures fetch entirely from the surviving second span. -/
theorem code {initial ram x i op} (h : ServicePlatform.Handoff initial ram)
    (keep : ∀ j, 0x117000 ≤ j → j < 0x117c39 → byte x j = ram j)
    (hop : op ≠ .dispatch) : ServicePlatformSettleNative.Code (byte x) i op := by
  intro body d
  dsimp only
  have bounds := ServicePlatformQuotaExtent.extent staged_paired d
  dsimp only at bounds
  have low : 0x18000 ≤ Sys.KBootQuota.offset i op := by
    cases i <;> cases op <;> first | decide | exact False.elim (hop rfl)
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  refine ServiceLoader.block_eq (by omega) ?_
  intro j hj
  rw [keep _ (by omega) (by omega), Nat.add_assoc]
  have eq := ServicePlatformSnapshot.loaded h (Sys.KBootQuota.offset i op + j)
    (by unfold ServicePlatformSnapshot.Window; omega)
  rw [ServicePlatformSnapshot.physical, ite_eq_left (by omega)] at eq
  exact eq

#print axioms text
#print axioms code
end FormLang.Architecture.ServicePlatformSettleCode
