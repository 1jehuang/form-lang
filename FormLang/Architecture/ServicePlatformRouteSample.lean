import FormLang.Architecture.ServicePlatformExitReport

namespace FormLang.Architecture.ServicePlatformRouteSample
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedPolicy BootSerialAccess

def called (x : XSt) : XSt := BootTraceSample.entry x outer.ra

theorem words {x : XSt} {i : Bool} (h : ServicePlatformExitSample.Sample x i) :
    let y := called x
    let p := y.m.mem (y.r 3 + 24)
    y.m.mem (y.r RSP + 128) = 129 ∧ p = x.m.mem (BootPair.token i + 24) ∧
    p = BootTraceSample.physical i ∧ y.m.mem p % 2^64 = 1 ∧
    y.m.mem (p+8) % 2^64 = (if i then 255 else 42) := by
  have l : BootTraceSample.Layout x (called x) i := BootTraceSample.layout h.incoming outer.ra
  have ptr : (called x).m.mem ((called x).r 3 + 24) = x.m.mem (BootPair.token i + 24) := by
    rw [l.job]; exact l.below _ (by cases i <;> decide)
  refine ⟨l.vector.trans h.vector, ptr,
    ptr.trans (BootTraceSample.metadata_eq staged_receipt h.metadata).1, ?_⟩
  dsimp only [called]
  have a := h.answer outer.ra
  cases i
  · rw [show ServiceHandoff.jobId false = .a from rfl, staged_answers.1] at a
    have ok := congrArg (fun f => f.ok.toNat) a
    have val := congrArg (fun f => f.value.toNat) a
    simp only [BootTraceSample.sample, Receipt.exitFrame, BitVec.toNat_ofNat] at ok val
    exact ⟨ok, val⟩
  · rw [show ServiceHandoff.jobId true = .b from rfl, staged_answers.2] at a
    have ok := congrArg (fun f => f.ok.toNat) a
    have val := congrArg (fun f => f.value.toNat) a
    simp only [BootTraceSample.sample, Receipt.exitFrame, BitVec.toNat_ofNat] at ok val
    exact ⟨ok, val⟩

theorem source {x i} (h : ServicePlatformExitSample.Sample x i) :
    let y := called x
    BootSerialReturn.S.mk (y.set 6 (y.m.mem (y.r 3+24))) 0x1003cc 0 [] =
      ServicePlatformExitReport.sourceAt i x := by
  dsimp only
  rw [(words h).2.1]
  rfl

#print axioms words
#print axioms source
end FormLang.Architecture.ServicePlatformRouteSample
