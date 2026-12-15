import FormLang.Architecture.ServicePlatformSelected

namespace FormLang.Architecture.ServicePlatformContinueCode
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformSnapshot
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)

variable {initial ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}

private theorem kept (d : Delivered ram x v u s m gf a) (o : ServicePlatformSelected.Selected v a z)
    (j : Nat) (key : ServicePlatformExitBytes.Key j) (low : j < 0x101130) :
    byte (output z) j = ram j := by
  exact (o.off j (by omega) (by omega) (.inl low) (by omega) (by omega)).trans
    ((d.kept j key).trans (ServicePlatformIntDescriptor.off ram ram j (by omega)))

theorem code_at (h : ServicePlatform.Handoff initial ram)
    (d : Delivered ram x v u s m gf a) (o : ServicePlatformSelected.Selected v a z) :
    ServicePlatformFirstCode.Text (byte (output z)) := by
  have window (q k : Nat) (lo : 0x1000 ≤ q) (hi : q+k ≤ 0x1db4) :
      ServiceLoader.block (byte (output z)) (0xff000+q) k =
        ((image ram ram).extract q (q+k)).data.toList := by
    apply ServiceLoader.block_eq
    · rw [size]; omega
    intro j hj
    rw [Nat.add_assoc, read ram ram (q+j) (by unfold Window; omega), physical,
      ite_eq_left (show q+j < 0x19000 by omega)]
    exact kept d o _ (.inl ⟨by omega, by omega⟩) (by omega)
  have cert := (admitted h ram).1
  obtain ⟨_, _, _, gate, resume⟩ := PairedImage.task_sites cert
  refine ⟨?_, ?_, ?_⟩
  · exact (window 0x111b 10 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) gate)
  · exact (window 0x1337 37 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) resume)
  · exact (window 0x135c 39 (by decide) (by decide)).trans
      (congrArg (fun b : ByteArray => b.data.toList) (PairedImage.restore_site cert))

theorem code (h : ServicePlatform.Handoff initial ram)
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ServicePlatformFirstCode.Text (byte (output z)) :=
  code_at h d (ServicePlatformSelected.project d o)

theorem gdt_at (d : Delivered ram x v u s m gf a) (o : ServicePlatformSelected.Selected v a z) :
    ∀ addr, 0x101070 ≤ addr → (addr+8 ≤ 0x1010b0 ∧ (addr+8 ≤ 0x10109a ∨ 0x1010a0 ≤ addr)) →
      word (byte (output z)) addr = word ram addr := by
  intro addr lo hi
  apply ServicePlatformYieldState.agree
  intro j low high
  exact kept d o j (.inr (.inl (by omega))) (by omega)

theorem gdt (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ∀ addr, 0x101070 ≤ addr → (addr+8 ≤ 0x1010b0 ∧ (addr+8 ≤ 0x10109a ∨ 0x1010a0 ≤ addr)) →
      word (byte (output z)) addr = word ram addr :=
  gdt_at d (ServicePlatformSelected.project d o)

#print axioms code_at
#print axioms code
#print axioms gdt_at
#print axioms gdt
end FormLang.Architecture.ServicePlatformContinueCode
