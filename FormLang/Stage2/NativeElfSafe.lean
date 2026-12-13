import FormLang.Stage2.NativeElfProof

/-! Dynamic safety of the production ELF writer. -/
namespace FormLang.Stage2.NativeElf
open Isa

-- Project safety from the same execution used by the serialization proof.
open Lean in
local macro "writerExec%" : term =>
  pure (mkIdent (Name.num `_private.FormLang.Stage2.NativeElfProof 0 ++
    `FormLang.Stage2.NativeElf.package_exec))

/-- Every accepted payload end gives a safe run, with no assumptions on
stale memory or the initial contents of the other registers. -/
theorem package_safe (s : MSt) (alloc : Nat)
    (valid : payload < s.regs 2 ∧ s.regs 2 ≤ payload + maxWords) :
    ∃ t, SafeLink.Run (Sys.gen package alloc) s t := by
  obtain ⟨t,_,_,safe,_⟩ := writerExec% s alloc
  exact ⟨t,safe valid⟩

end FormLang.Stage2.NativeElf
