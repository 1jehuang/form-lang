import FormLang.Stage2.NativePassProof
import FormLang.Stage2.NativeElf
import FormLang.Stage2.NativePatchProof
import FormLang.Stage2.SysReloc

/-! Frame guarantees independent of successful branch relocation. -/
namespace FormLang.Stage2.NativePass
open Isa SelfHost SelfHost.Stage1 NativeRuntime NativeCompiler

theorem image_gap {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat)
    (a : Nat) (lo : table + maxRecords < a) (hi : a < payload) :
    image C m table payload a = m a :=
  image_frame _ _ _ _ _ (.inr (by omega)) (.inl hi)

/-- The table includes the final entry, but ends strictly before publication.
The payload starts after the entire ELF shell. -/
theorem image_shell {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat)
    {a : Nat} (lo : NativeElf.base - 1 ≤ a) (hi : a < payload) :
    image C m table payload a = m a := by
  have sep : table + maxRecords < NativeElf.base - 1 := layout.2.1
  exact image_frame _ _ _ _ _ (.inr (by omega)) (.inl hi)

theorem image_publication {C : List Instr} (fits : C.length ≤ maxRecords) (m : Nat → Nat) :
    image C m table payload (NativeElf.base - 1) = m (NativeElf.base - 1) :=
  image_shell fits m (Nat.le_refl _) (by decide)

/-- No assumption on the branch targets or distances is needed. -/
theorem pass_publication (C : List Instr) (ok : ∀ i ∈ C, Admitted i)
    (fits : C.length ≤ maxRecords) (s : MSt) (input : At s.mem OUT (assemble C))
    (len : s.mem (OUT-1) = OUT + 4*C.length) :
    let D := compile (Sys.gen (pass NativeLiteral.emit))
    ∃ t c, Steps D 0 s D.length t c ∧ RelocationReady C t ∧
      t.mem (NativeElf.base - 1) = s.mem (NativeElf.base - 1) := by
  obtain ⟨t,c,run,ready,mem⟩ := pass_correct C ok fits s input len
  exact ⟨t,c,run,ready,by rw [mem,image_publication fits]⟩

end FormLang.Stage2.NativePass
