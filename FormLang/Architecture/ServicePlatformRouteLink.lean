import FormLang.Architecture.ServicePlatformExitReport

/-! Read permissions and word preservation at the receipt guard, on one snapshot. -/
namespace FormLang.Architecture.ServicePlatformRouteLink
open Backend.X64 Backend.X64.Dispatch Backend.X64ShippedAccept BootTraceSample BootSerialAccess

variable {x : XSt} {i : Bool}

theorem hits (h : ServicePlatformExitSample.Sample x i) :
    let y := entry x outer.ra
    let p := y.m.mem (y.r 3 + 24)
    Low.Hit y.m (y.r RSP + 128) false ∧ Low.Hit y.m (y.r 3 + 24) false ∧
    Low.Hit y.m p false ∧ Low.Hit y.m (p + 8) false := by
  have rd : Low.Hit x.m (physical i) false := by
    have wr : Low.Hit x.m (physical i) true := h.data 0 (by decide)
    obtain ⟨lo,f,look,_,perm,addr⟩ := wr
    refine ⟨lo,f,look,rfl,?_,addr⟩
    simp [X86.allowed] at perm ⊢
    grind
  have a := operand_hits h.incoming staged_receipt h.metadata rd outer.ra
  exact ⟨a.1,a.2.1,a.2.2.2.2⟩

theorem kept (h : ServicePlatformExitSample.Sample x i) :
    let y := entry x outer.ra
    let p := y.m.mem (y.r 3 + 24)
    y.m.mem (y.r RSP + 128) = x.m.mem (x.r RSP) ∧ p = x.m.mem (BootPair.token i + 24) ∧
    y.m.mem p = x.m.mem p ∧ y.m.mem (p + 8) = x.m.mem (p + 8) := by
  have l := layout h.incoming outer.ra
  generalize entry x outer.ra = y at l ⊢
  obtain ⟨_,a,b,_⟩ := read_bounds i
  dsimp only
  rw [l.job,l.below (BootPair.token i + 24) (by omega)]
  have ptr := (metadata_eq staged_receipt h.metadata).1
  exact ⟨l.vector,rfl,l.below _ (by omega),l.below _ (by omega)⟩

#print axioms hits
#print axioms kept
end FormLang.Architecture.ServicePlatformRouteLink
