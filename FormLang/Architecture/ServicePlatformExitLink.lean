import FormLang.Architecture.ServicePlatformExitBytes

/-! Physical byte linkage through the reset CALL after the stores.
This does not establish instruction fetch or retirement. -/
namespace FormLang.Architecture.ServicePlatformExitLink
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformSnapshot

theorem setup : BootExitToReset.SetupBytes staged := Backend.X64StagedPolicy.staged_setup

set_option maxRecDepth 4096 in
private theorem resetBytes {b : ByteArray} (p : PairedImage.accept b) (r : Receipt.accept b)
    (s : BootExitToReset.SetupBytes b) : BootSerialAccess.span b 0x1cb0 100 = Scrub.resetBytes := by
  have reset := (BootExitToReset.sites p r s).2.2.2.2
  change b.extract 0x1cb0 (0x1cb0+100) = _ at reset
  unfold BootSerialAccess.span
  exact (congrArg (fun t : ByteArray => t.data.toList) reset).trans List.toList_toArray

theorem code {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (keep : ∀ a, ServicePlatformExitBytes.Key a → m a = ServicePlatformIntDescriptor.overlay ram ram a) :
    ServiceLoader.block m 0x100223 237 = ServiceLoader.block ram 0x100223 237 ∧
    ServiceLoader.block m 0x10050b 22 = BootSerialAccess.span staged 0x150b 22 ∧
    ServiceLoader.block m 0x100cb0 100 = Scrub.resetBytes := by
  have same (a : Nat) (lo : 0x100000 ≤ a) (hi : a < 0x101000) : m a = ram a :=
    (keep a (.inl ⟨lo,hi⟩)).trans (ServicePlatformIntDescriptor.off ram ram a (by omega))
  have slice (a n : Nat) (lo : 0x1000 ≤ a) (hi : a+n ≤ 0x1db4) :
      ServiceLoader.block m (0xff000+a) n = BootSerialAccess.span staged a n := by
    have sz : 0x191c2 ≤ staged.size := by
      have ok := staged_receipt
      simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
      exact ok.1
    refine ServiceLoader.block_eq (by omega) ?_
    intro j hj
    have eq := loaded h (a+j) (.inl ⟨by omega,by omega⟩)
    rw [physical, ite_eq_left (by omega)] at eq
    rw [same _ (by omega) (by omega), Nat.add_assoc]
    exact eq
  refine ⟨?_,slice 0x150b 22 (by decide) (by decide),
    (slice 0x1cb0 100 (by decide) (by decide)).trans ?_⟩
  · apply congrArg List.ofFn
    funext j
    exact same (0x100223+j.val) (by omega) (by omega)
  · exact resetBytes Backend.X64ShippedPaired.staged_paired staged_receipt setup

#print axioms setup
#print axioms code
end FormLang.Architecture.ServicePlatformExitLink
