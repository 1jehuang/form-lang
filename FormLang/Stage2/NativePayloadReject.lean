import FormLang.Stage2.NativeBackendSafe
import FormLang.Stage2.NativeLiteralSafe

/-! Safe rejection at the two independent native size checks. The first pass
limits input records. The writer limits the expanded payload including ECALL. -/
namespace FormLang.Stage2.NativeElf
open Isa SafeLink

-- Abstract the layout to keep the kernel from expanding large subtractions.
private def guarded (base payload maxWords : Nat) (construct : Stmt) :=
  Stmt.seq (.seq (.basic (.li 3 (base-1))) (.seq (.basic (.li 4 0)) (.basic (.st 3 4)))) <|
  .seq (.basic (.li 9 1)) <| .seq (.basic (.li 3 (payload+1))) <| .seq (.basic (.sub 4 3 2)) <|
  .seq (.basic (.li 3 (payload+maxWords))) <| .seq (.basic (.sub 5 2 3)) <|
  .seq (.basic (.add 4 4 5)) (.ifz 4 construct .skip)

private theorem guard_reject (base payload maxWords : Nat) (s : MSt) (construct : Stmt)
    (addr : 0x1200 ≤ base-1 ∧ base-1 < Resource.memoryEnd) (small : payload + 1 < 2^64)
    (word : s.regs 2 < 2^64)
    (bad : ¬ (payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords)) :
    ∃ t, Run (guarded base payload maxWords construct) s t ∧ t.regs 2 = s.regs 2 ∧
      t.mem = upd s.mem (base-1) 0 := by
  have safe : payload + 1 - s.regs 2 + (s.regs 2 - (payload + maxWords)) < 2^64 := by omega
  have nz : payload + 1 - s.regs 2 + (s.regs 2 - (payload + maxWords)) ≠ 0 := by omega
  unfold guarded
  exact ⟨_, .seq (.seq (.basic trivial) (.seq (.basic trivial) (.basic addr))) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic trivial) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic safe) <|
    .ifz_nz nz .skip, rfl, rfl⟩

/-- The writer only invalidates the old publication on an empty or excessive
payload. Even the sum of the two guard differences fits in a machine word. -/
theorem package_reject (s : MSt) (alloc : Nat) (word : s.regs 2 < 2^64)
    (bad : ¬ (payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords)) :
    ∃ t, Run (Sys.gen package alloc) s t ∧ t.regs 2 = s.regs 2 ∧
      t.mem = upd s.mem (base-1) 0 := by
  -- Keep the skipped construction opaque when matching the generated guard.
  unfold package
  generalize h : Sys.ifZero (Sys.arg 4) _ (Sys.emit .skip) = choice
  have shape : ∃ b, choice = Sys.ifZero (Sys.arg 4) b (Sys.emit .skip) := ⟨_,h.symm⟩
  obtain ⟨b,rfl⟩ := shape
  exact guard_reject base payload maxWords s (Sys.gen b alloc) (by decide) (by decide) word bad

end FormLang.Stage2.NativeElf
