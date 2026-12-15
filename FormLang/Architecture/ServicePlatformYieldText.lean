import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldText
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired BootByteWalk

/-- Stop at the end of the first PT_LOAD, not at the next page. -/
def Text (m : Bytes) : Prop :=
  ∀ a, 0x100000 ≤ a → a < 0x100db4 → m a = staged[a-0xff000]?.getD 0

variable {m : Bytes}

private theorem window (h : Text m) (off stop : Nat) {a n : Nat}
    (start : a-0xff000 = off) (finish : off+n = stop) (lo : 0x100000 ≤ a) (hi : a+n ≤ 0x100db4) :
    ServiceLoader.block m a n = (staged.extract off stop).data.toList := by
  have size : 0x191c2 ≤ staged.size := by
    have ok := staged_receipt
    simp only [Receipt.accept, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1
  subst stop off
  apply ServiceLoader.block_eq (by omega)
  intro j hj
  rw [h _ (by omega) (by omega), show a+j-0xff000 = a-0xff000+j by omega]

theorem Text.interrupt (h : Text m) :
    ServiceLoader.block m 0x100223 237 = PairedImage.interruptBytes.data.toList := by
  refine (window h 0x1223 0x1310 (by decide) (by decide) (by decide) (by decide)).trans ?_
  exact congrArg (fun b : ByteArray => b.data.toList) (PairedImage.interrupt_site staged_paired)

theorem Text.call (h : Text m) :
    ServiceLoader.block m 0x100310 39 = PairedImage.callBytes.data.toList := by
  refine (window h 0x1310 0x1337 (by decide) (by decide) (by decide) (by decide)).trans ?_
  exact congrArg (fun b : ByteArray => b.data.toList) (PairedImage.dispatch_site staged_paired).1

set_option maxRecDepth 4096

theorem Text.dispatch (h : Text m) :
    ServiceLoader.block m 0x100640 73 = Dispatch.expected := by
  refine (window h 0x1640 0x1689 (by decide) (by decide) (by decide) (by decide)).trans ?_
  have site := (PairedImage.dispatch_site staged_paired).2
  rw [show Dispatch.expected.length = 73 by decide +kernel] at site
  rw [show 0x1640 + 73 = 0x1689 by decide] at site
  rw [site]

private theorem traceSite : staged.extract 0x1383 0x140d = ⟨Receipt.traceBytes.toArray⟩ := by
  exact Receipt.linked staged_receipt (off := 0x1383) (bs := Receipt.traceBytes) (by
    unfold Receipt.spans
    iterate 5 apply List.Mem.tail
    exact .head _)

theorem Text.trace (h : Text m) : ServiceLoader.block m 0x100383 14 =
    [0x48,0x81,0xbc,0x24,0x80,0,0,0,0x80,0,0,0,0x74,0x7b] := by
  have slice : staged.extract 0x1383 0x1391 =
      (⟨Receipt.traceBytes.toArray⟩ : ByteArray).extract 0 14 := by
    rw [← traceSite, ByteArray.extract_extract]; rfl
  refine (window h 0x1383 0x1391 (by decide) (by decide) (by decide) (by decide)).trans ?_
  refine (congrArg (fun b : ByteArray => b.data.toList) slice).trans ?_
  decide +kernel

theorem Text.ret (h : Text m) : ServiceLoader.block m 0x10040c 1 = [0xc3] := by
  have slice : staged.extract 0x140c 0x140d =
      (⟨Receipt.traceBytes.toArray⟩ : ByteArray).extract 137 138 := by
    rw [← traceSite, ByteArray.extract_extract]; rfl
  refine (window h 0x140c 0x140d (by decide) (by decide) (by decide) (by decide)).trans ?_
  refine (congrArg (fun b : ByteArray => b.data.toList) slice).trans ?_
  decide +kernel

end FormLang.Architecture.ServicePlatformYieldText
