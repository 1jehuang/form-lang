import FormLang.Architecture.ServicePlatformSetup

namespace FormLang.Architecture.ServicePlatformInstallLink
open Backend.X64ShippedAccept Backend.X64ShippedPaired BootByteWalk ServicePlatformSnapshot

variable {initial ram : Bytes}

private theorem site (h : ServicePlatform.Handoff initial ram) (off n : Nat)
    (bound : Window off (off+n)) (low : off+n ≤ 0x19000) :
    ServiceLoader.block ram (0xff000+off) n =
      (staged.extract off (off+n)).data.toList := by
  have sz : 0x191c2 ≤ staged.size := by rw [stagedView.size]; decide +kernel
  apply ServiceLoader.block_eq (by omega)
  intro j hj
  have eq := loaded h (off+j) (by unfold Window at *; omega)
  rw [physical, ite_eq_left (by omega), ← Nat.add_assoc] at eq
  exact eq

/-- All six installation sites come from the same post-handoff memory. -/
theorem sites (h : ServicePlatform.Handoff initial ram) :
    ServiceLoader.block ram 0x10007d 76 = PairedImage.idtSetup.data.toList ∧
    ServiceLoader.block ram 0x100125 25 = PairedImage.gateWriter.data.toList ∧
    ServiceLoader.block ram 0x1010ae 10 = PairedImage.idtr.data.toList ∧
    ServiceLoader.block ram 0x1000c9 77 = BootPortSetup.bytes.data.toList ∧
    ServiceLoader.block ram 0x100116 5 = [0xe8,0xf2,2,0,0] ∧
    ServiceLoader.block ram 0x100049 15 = [0x66,0xb8,16,0,0x8e,0xd8,0x8e,0xc0,0x8e,0xd0,0xbc,0x50,0xcf,0x10,0] := by
  refine ⟨(site h 0x107d 76 (by decide) (by decide)).trans ?_,
    (site h 0x1125 25 (by decide) (by decide)).trans ?_,
    (site h 0x20ae 10 (by decide) (by decide)).trans ?_,
    (site h 0x10c9 77 (by decide) (by decide)).trans ?_,
    (site h 0x1116 5 (by decide) (by decide)).trans ?_,
    (site h 0x1049 15 (by decide) (by decide)).trans ?_⟩
  all_goals rw [stagedView.extract]; decide +kernel

#print axioms sites
end FormLang.Architecture.ServicePlatformInstallLink
