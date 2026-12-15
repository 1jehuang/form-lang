import FormLang.Architecture.ServicePlatformSettleStep

namespace FormLang.Architecture.ServicePlatformSettleBranch
open Backend.X64 BootByteWalk ServicePlatformSettleStep ServicePlatformSettleDecode
open BootSerialReturn (S)
open ServicePlatformFrontStep (cmp)
open ServicePlatformInitABI (flags tested)

variable {m : Bytes} {i : Bool} {x : XSt}

/-- After a successful scan, the matching comparison leaves the tested flags. -/
theorem branch (txt : ServicePlatformYieldText.Text m) (job : x.r 3 = BootPair.token i)
    (zf : x.zf = true) (t : S) :
    Path m (atPC t x 0x10052f) (atPC t (tested x) (block i)) (if i then 5 else 3) := by
  obtain ⟨a,b,c⟩ := (scan txt).2.2.2.2
  obtain ⟨d,e⟩ := peer txt
  have hit : cmp x (x.r 3) (BootPair.token i) = tested x := by
    rw [job]
    simp [cmp, ServicePlatformFrontSave.flags, tested, flags]
  cases i
  · refine .step a ?_
    simp only [act, atPC, zf, ite_true]
    refine .step b (.step c ?_)
    change cmp x (x.r 3) 0x109000 = tested x at hit
    simp only [act, hit]
    exact .refl _
  · refine .step a ?_
    simp only [act, atPC, zf, ite_true]
    refine .step b (.step c ?_)
    have miss : (cmp x (x.r 3) 0x109000).zf = false := by rw [job]; rfl
    simp only [act, miss, Bool.false_eq_true, ite_false]
    refine .step d (.step e ?_)
    change cmp x (x.r 3) 0x113000 = tested x at hit
    change Path m (act (.jne 0x101050) 6 (atPC t (cmp x (x.r 3) 0x113000) 0x1005be)) _ 0
    rw [hit]
    exact .refl _

/-- An unrecognized job word takes the second JNE to the guard exit. -/
theorem reject (txt : ServicePlatformYieldText.Text m) (zf : x.zf = true)
    (badA : x.r 3 % 2^64 ≠ 0x109000) (badB : x.r 3 % 2^64 ≠ 0x113000) (t : S) :
    ∃ y, Path m (atPC t x 0x10052f) (atPC t y 0x101050) 5 := by
  obtain ⟨a,b,c⟩ := (scan txt).2.2.2.2
  obtain ⟨d,e⟩ := peer txt
  refine ⟨cmp x (x.r 3) 0x113000, .step a ?_⟩
  simp only [act, atPC, zf, ite_true]
  refine .step b (.step c ?_)
  have ha : (cmp x (x.r 3) 0x109000).zf = false := decide_eq_false badA
  simp only [act, ha, Bool.false_eq_true, ite_false]
  refine .step d (.step e ?_)
  have hb : (cmp x (x.r 3) 0x113000).zf = false := decide_eq_false badB
  change Path m (act (.jne 0x101050) 6 (atPC t (cmp x (x.r 3) 0x113000) 0x1005be)) _ 0
  simp only [act, atPC, hb, Bool.false_eq_true, ite_false]
  exact .refl _

#print axioms branch
#print axioms reject
end FormLang.Architecture.ServicePlatformSettleBranch
