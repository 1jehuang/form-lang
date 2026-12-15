import FormLang.Architecture.ServicePlatformInitLane

namespace FormLang.Architecture.ServicePlatformInstallDecision
open Backend.X64 Sys.KBootQuota ServicePlatformInitABI

/-- Bill the live lane against the launch's ledger, without identifying the
intermediate memories chosen by the two witnesses. -/
theorem billed {b i x z m n k r} (state : ServicePlatformInitABI.State x m)
    (lane : ServicePlatformInitLane.Lane b i x z m n k) (start : Launch r m i n) :
    ∃ u ra rd, Call r i .reserve (setup m i) u 1 ∧ Call r i .dispatch u n 1 ∧
      k = (7 + (Branch.bill (Quota.Low.source i .reserve)
        (args ra (arena (setup m i)) 0 ((setup m i) (Sys.KBootQuota.saved i)))).2 + 6) +
        (7 + (Branch.bill (Quota.Low.source i .dispatch)
          (args rd (arena u) 0 (u (Sys.KBootQuota.saved i)))).2 + 6) := by
  obtain ⟨valid,u,res,_,dis⟩ := start
  obtain ⟨y,_,_,_,left,right,total⟩ := lane.calls
  obtain ⟨v,⟨_,code,run,stop,_⟩,_,backEq⟩ := left.path
  obtain ⟨_,path,_,post⟩ := Quota.Low.billed left.entry res code.1
  obtain ⟨rfl,cost⟩ := ret_det stop run path
  -- The actual return state now represents u, so dispatch can use its saved word.
  obtain ⟨prepared,_,small⟩ := ServicePlatformInitPrepare.prepare_state state valid
  obtain ⟨_,_,_,_,_,low⟩ := id res
  have ready : ServicePlatformInitABI.State y u := by
    rw [backEq]
    exact (ServicePlatformInitDecision.leave prepared low post).2.1
  have saved : u (Sys.KBootQuota.saved i) < 2^64 := by
    rw [low _ (by cases i <;> decide)]
    exact small
  have entry := ServicePlatformInitDecision.enter ready saved (ServicePlatformInitCode.dispatchPC i)
  obtain ⟨_,⟨_,code',run',stop',_⟩,_⟩ := right.path
  obtain ⟨_,path',_⟩ := Quota.Low.billed entry dis code'.1
  exact ⟨u,_,_,res,dis,total.trans (congr (congrArg Nat.add cost) (ret_det stop' run' path').2)⟩

#print axioms billed
end FormLang.Architecture.ServicePlatformInstallDecision
