import FormLang.Architecture.ServicePlatformSettleScan

namespace FormLang.Architecture.ServicePlatformSettleDirty
open Backend.X64 BootByteWalk
open BootSerialReturn (S)
open ServicePlatformSettleStep ServicePlatformSettleDecode ServicePlatformSettleScan
open Sys.KBootQuota (data)

/-- The first nonzero machine word ends the scan and takes the refusal branch. -/
theorem refuse {m : Bytes} {x : XSt} {i : Bool} {j : Nat}
    (txt : ServicePlatformYieldText.Text m)
    (job : x.r 3 = BootPair.token i) (df : x.df = false)
    (base : x.m.mem (BootPair.token i + 24) = 8 * data i) (t : S)
    (lt : j < 1024) (clear : ∀ k, k < j → x.m.mem (8 * data i + 8*k) = 0)
    (bad : x.m.mem (8 * data i + 8*j) % 2^64 ≠ 0) :
    ∃ y, Path m (atPC t x 0x100521) (atPC t y 0x101050) (3+j+2) ∧
      y.m.mem = x.m.mem ∧ y.r 1 = 1023 - j := by
  obtain ⟨y,path,h⟩ := cut txt job df base t (Nat.le_of_lt lt) clear
  have ne : y.r 1 ≠ 0 := by rw [h.count]; omega
  have miss : (scanWord y).zf = false := by
    change decide (y.r 0 % 2^64 = y.m.mem (y.r 7) % 2^64) = false
    rw [h.acc,h.ptr,h.mem,Nat.zero_mod]
    exact decide_eq_false (Ne.symm bad)
  obtain ⟨_,_,_,sc,jn,_⟩ := scan txt
  refine ⟨scanWord y,path.trans (k := 2) ?_,h.mem,?_⟩
  · rw [ServicePlatformSettleScan.next,ite_eq_right (Nat.ne_of_lt lt)]
    refine .step sc ?_
    simp only [act,atPC,ne,ite_false,miss,Bool.false_and,Bool.false_eq_true]
    refine .step jn ?_
    simp only [act,miss,Bool.false_eq_true,ite_false]
    exact .refl _
  · change y.r 1 - 1 = _
    rw [h.count]; omega

#print axioms refuse
end FormLang.Architecture.ServicePlatformSettleDirty
