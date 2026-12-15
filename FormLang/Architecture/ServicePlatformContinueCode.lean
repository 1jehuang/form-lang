import FormLang.Architecture.ServicePlatformExitFrame

namespace FormLang.Architecture.ServicePlatformContinueCode
open Backend.X64 Backend.X64ShippedAccept BootByteWalk ServicePlatformSnapshot
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)

variable {initial ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}

private theorem kept (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z)
    (j : Nat) (key : ServicePlatformExitBytes.Key j) (low : j < 0x101130) :
    byte (output z) j = ram j := by
  exact (ServicePlatformExitFrame.off d o j (by omega) (by omega) (.inl low)).trans
    ((d.kept j key).trans (ServicePlatformIntDescriptor.off ram ram j (by omega)))

theorem code (h : ServicePlatform.Handoff initial ram)
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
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

theorem gdt (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ∀ addr, 0x101070 ≤ addr → addr+8 ≤ 0x1010b0 → word (byte (output z)) addr = word ram addr := by
  intro addr lo hi
  apply ServicePlatformYieldState.agree
  intro j low high
  exact kept d o j (.inr (.inl ⟨by omega, by omega⟩)) (by omega)

#print axioms code
#print axioms gdt
end FormLang.Architecture.ServicePlatformContinueCode
