import FormLang.Architecture.ServicePlatformFrontStep

namespace FormLang.Architecture.ServicePlatformFrontRefuse
open Backend.X64 BootByteWalk ServicePlatformFrontDecode ServicePlatformFrontStep
open ServicePlatformYieldText (Text)
open BootSerialReturn (S)

variable {m : Bytes} {x y : XSt}

private theorem advance {s : S} {op : Op} {len n : Nat}
    (f : fetch m s.pc = some (op,len)) (rest : run m n (act op len s) = none) :
    run m (n+1) s = none := by
  rw [run, ServicePlatformControl.run, f]
  exact rest

private theorem stop {s : S} {n : Nat} (f : fetch m s.pc = none) :
    run m (n+1) s = none := by
  rw [run, ServicePlatformControl.run, f]
  rfl

private theorem outside : fetch m 0x101050 = none := by
  rw [fetch, ite_eq_right (by decide)]

theorem badCS (h : Text m) (bad : x.m.mem (x.r RSP + 24) % 2^64 ≠ 0x23) :
    enter m x = none := by
  obtain ⟨a,b,c⟩ := head h
  have fail : run m 28 (start x) = none := by
    refine advance a (advance b (advance c (stop ?_)))
    change fetch m (if decide (x.m.mem (x.r RSP + 24) % 2^64 = 0x23) then 0x100246 else 0x101050) = none
    simp [bad, outside]
  rw [enter, fail]
  rfl

set_option maxRecDepth 4096 in
private theorem fallthrough (h : Text m) : fetch m 0x10028a = none := by
  unfold fetch
  rw [h.interrupt]
  decide +kernel

/-- Timer handling is outside this synchronous CALL slice. -/
theorem timer (h : Text m) (vec : y.m.mem (y.r RSP + 120) % 2^64 = 32) :
    run m 3 ⟨y,0x100282,0,[]⟩ = none := by
  obtain ⟨_,_,_,_,_,_,_,a,b,_⟩ := tail h
  refine advance a (advance b (stop ?_))
  simp [act, cmp, ServicePlatformFrontSave.flags, vec, fallthrough h]

theorem badStack (h : Text m) (bad : y.r RSP % 2^64 ≠ y.r 0 % 2^64) :
    run m 8 ⟨y,0x10026c,0,[]⟩ = none := by
  obtain ⟨_,_,a,b,_⟩ := tail h
  refine advance a (advance b (stop ?_))
  simp [act, cmp, ServicePlatformFrontSave.flags, bad, BootSerialReturn.jump, outside]

theorem badRoot (h : Text m) (bad : y.r 0 % 2^64 ≠ y.m.mem (y.r 3 + 8) % 2^64) :
    run m 5 ⟨y,0x100278,0,[]⟩ = none := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := tail h
  refine advance a (advance b (stop ?_))
  simp [act, cmp, ServicePlatformFrontSave.flags, bad, BootSerialReturn.jump, outside]

#print axioms badCS
#print axioms timer
#print axioms badStack
#print axioms badRoot
end FormLang.Architecture.ServicePlatformFrontRefuse
