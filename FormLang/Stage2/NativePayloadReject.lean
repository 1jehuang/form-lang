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

namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost Backend.Rv64 SafeLink

-- Reuse the exact linking and span-check lemmas from the accepted and
-- guarded paths without making either internal helper a public interface.
open Lean in
local macro "backend%" mod:ident n:ident : term =>
  pure (mkIdent (Name.num (`_private.FormLang.Stage2 ++ mod.getId) 0 ++
    (`FormLang.Stage2.NativeBootstrap ++ n.getId)))

-- Even a payload rejected by the writer fits in the larger scratch window.
private theorem payload_bound {C : List Instr} {xs : List RInstr}
    (fits : C.length ≤ NativePass.maxRecords) (ok : lowerA C = .ok xs) :
    NativeElf.payload + xs.length ≤ Resource.memoryEnd := by
  obtain ⟨pre,eq,len⟩ := (lowerFrom_layout C C 0 xs ok).2
  have slots := SysReloc.capacity C C.length
  rw [start_len, Nat.min_self] at slots
  have room : NativePass.payload + 8 * NativePass.maxRecords + 1 ≤ Resource.memoryEnd :=
    NativePass.layout.2.2
  rw [← payload_layout.2.1, eq, List.length_append, List.length_singleton, len]
  omega

/-- The input fits the record table and relocates successfully, but the full
expanded payload (including ECALL) exceeds the writer's publication limit. -/
theorem payload_reject {p : Stmt} {s : MSt} {xs : List RInstr} (ready : Ready p s)
    (fits : (compile p).length ≤ NativePass.maxRecords) (ok : lowerA (compile p) = .ok xs)
    (over : 0xec000 < xs.length * 4) :
    ∃ t, Block body s t ∧ t.mem (NativeElf.base-1) = 0 := by
  have valid := (admission (C := compile p) (k := 0) (rest := compile p) ok).1
  have normal := ordinary valid
  have words : Reloc.words (compile p) = .ok (xs.map RInstr.encode) := by
    rw [Reloc.words_eq,lower,lowerProgram,ite_eq_right (by simp [normal]),ok]; rfl
  obtain ⟨input,len⟩ := save_input ready
  have safe := NativePass.pass_safe NativeLiteral.emit_safe NativeRuntime.dispatch_safe
    NativeRuntime.read_safe _ valid fits (save s) input len
  obtain ⟨a,first,prepared⟩ := NativePass.linked_pass valid fits input len safe
  let pass := NativePass.pass NativeLiteral.emit
  let n := nextBase pass 16
  obtain ⟨b,second,_,cursor,flag,_⟩ := NativeReloc.codegen_safe n prepared fits normal words
  rw [payload_layout.2.1,List.length_map] at cursor
  have word : b.regs 2 < 2^64 := by
    rw [cursor]; exact Nat.lt_of_le_of_lt (payload_bound fits ok) (by decide)
  obtain ⟨t,last,_,mem⟩ := NativeElf.package_reject b (nextBase NativeBranch.codegen n) word
    (by unfold NativeElf.maxWords; omega)
  rw [body_eq]
  refine ⟨t,(backend% NativeBackendSafe linked_blocks) pass NativeBranch.codegen NativeElf.package
    first prepared.status second flag last,?_⟩
  rw [mem,upd,ite_eq_left rfl]

/-- The record span alone forces the first status, before any record is
read. The guard's invalidation survives because the writer is skipped. -/
theorem records_reject {p : Stmt} {s : MSt} (ready : Ready p s)
    (over : NativePass.maxRecords < (compile p).length) :
    ∃ t, Block body s t ∧ t.mem (NativeElf.base-1) = 0 := by
  have len := (save_input ready).2
  obtain ⟨t,run,mem,nz⟩ := (backend% NativeFailureSafe reject_large) OUT NativePass.payload
    NativePass.table NativePass.maxRecords (NativePass.tramp NativePass.body) (save s)
    (by decide) (by omega)
  have fail : NativeFailure s t := by
    refine ⟨t,?_,fun a _ _ => congrFun mem a,.inl ⟨nz,rfl⟩⟩
    rw [NativePass.generated]; exact run.block
  obtain ⟨block,keep⟩ := fail.skip_package NativeElf.package
  rw [body_eq]
  exact ⟨t,block,keep.trans ready.2.2⟩

end FormLang.Stage2.NativeBootstrap
