import FormLang.Architecture.ServicePlatformExitSerial

/-! Physical linkage of the final reporting routine, UART helper and both banners. -/
namespace FormLang.Architecture.ServicePlatformFinalText
open Backend.X64 Backend.X64ShippedAccept BootByteWalk

structure Linked (m : Bytes) : Prop where
  finish : ServiceLoader.block m 0x101044 39 = Receipt.finishBytes
  putc : ServiceLoader.block m 0x101031 19 = Receipt.putcBytes
  message : ServiceLoader.block m 0x100d94 32 =
    Receipt.banner true ++ [0] ++ Receipt.banner false ++ [0]

theorem linked {initial ram m : Bytes} (h : ServicePlatform.Handoff initial ram)
    (keep : ∀ j, ServicePlatformExitBytes.Key j →
      m j = ServicePlatformIntDescriptor.overlay ram ram j) : Linked m := by
  have read (a n : Nat) (bs : Receipt.Bytes) (len : bs.length = n)
      (range : (0x1000 ≤ a ∧ a+n ≤ 0x1db4) ∨ (0x2010 ≤ a ∧ a+n ≤ 0x20b8 ∧ (a+n ≤ 0x209a ∨ 0x20a0 ≤ a)))
      (mem : (a, bs) ∈ Receipt.spans) : ServiceLoader.block m (0xff000+a) n = bs := by
    rw [ServicePlatformExitSerial.slice h keep a n range, BootSerialAccess.span,
      ← len, Receipt.linked staged_receipt mem]
  constructor
  · refine read 0x2044 39 _ (by decide) (by decide) ?_
    unfold Receipt.spans
    iterate 9 apply List.Mem.tail
    exact .head _
  · refine read 0x2031 19 _ (by decide) (by decide) ?_
    unfold Receipt.spans
    iterate 8 apply List.Mem.tail
    exact .head _
  · refine read 0x1d94 32 _ (by decide) (by decide) ?_
    unfold Receipt.spans
    iterate 6 apply List.Mem.tail
    exact .head _

#print axioms linked
end FormLang.Architecture.ServicePlatformFinalText
