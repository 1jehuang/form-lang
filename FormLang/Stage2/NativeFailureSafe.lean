import FormLang.Stage2.NativePublication
import FormLang.Stage2.SafeTrampoline

/-! Failure after entry to native translation. The guard, input save, both
status tests and publication are proved here. Safe execution, status and
write frames of the selected passes are explicit inputs, not a claim that
all malformed record streams terminate or that every error is detected. -/
namespace FormLang.Stage2.NativeBootstrap
open Isa SelfHost SafeLink

/-- Only the gap above the inclusive table end and below the first payload
word matters. Neither the table nor the partially emitted image need be clean. -/
def GapFrame (s t : MSt) : Prop :=
  ∀ a, NativePass.table + NativePass.maxRecords < a → a < NativePass.payload →
    t.mem a = s.mem a

/-- A nonzero first status requires no relocation certificate. A nonzero
second status requires the actual relocation block at its allocated base. -/
def RejectedBlocks (pass reloc : Sys.Sys Unit) (s t : MSt) : Prop :=
  ∃ a, Block (Sys.gen pass) (save s) a ∧ GapFrame (save s) a ∧
    ((a.regs 12 ≠ 0 ∧ t = a) ∨
     (a.regs 12 = 0 ∧ Block (Sys.gen reloc (nextBase pass 16)) a t ∧
       t.regs 12 ≠ 0 ∧ GapFrame a t))

abbrev NativeFailure := RejectedBlocks (NativePass.pass NativeLiteral.emit) NativeBranch.codegen

private theorem prepend {b code s t} (ok : SafeAt Resource.memoryEnd (.basic b) s)
    (rest : Block code (execB b s) t) : Block (.seq (.basic b) code) s t :=
  Block.seq (Run.basic (b := b) (s := s) ok).block rest

/-- Both rejection branches execute `skip` instead of entering the package.
Even replacing the entire package by arbitrary code gives the same exit state. -/
theorem RejectedBlocks.skip_package {pass reloc s t} (bad : RejectedBlocks pass reloc s t)
    (pack : Sys.Sys Unit) : Block (blockStmt pass reloc pack) s t ∧
      t.mem (NativeElf.base-1) = s.mem (NativeElf.base-1) := by
  obtain ⟨a,first,frame,outcome⟩ := bad
  have before : a.mem (NativeElf.base-1) = s.mem (NativeElf.base-1) := by
    exact frame _ NativePass.layout.2.1 (by decide)
  have addr : 0x1200 ≤ IN - 1 ∧ IN - 1 < Resource.memoryEnd := by decide
  constructor
  · unfold blockStmt
    refine prepend (by trivial) <| prepend (by exact addr) <|
      Block.seq first ?_
    rcases outcome with ⟨nz,rfl⟩ | ⟨zero,second,nz,_⟩
    · exact Block.ifz_nz nz Run.skip.block
    · exact Block.ifz_z zero (second.seq (Block.ifz_nz nz Run.skip.block))
  · rcases outcome with ⟨_,rfl⟩ | ⟨_,_,_,keep⟩
    · exact before
    · exact (keep _ NativePass.layout.2.1 (by decide)).trans before

/-- State at the guard's branch, including the unconditional invalidation. -/
def guardStart (s : MSt) :=
  execB (.sub 8 8 3) <| execB (.li 8 1) <| execB (.ld 3 1) <| execB (.li 1 LENW) <|
  execB (.st 1 2) <| execB (.li 2 0) <| execB (.li 1 (NativePass.elf-1)) s

theorem guard_enter {s t : MSt} {code : Stmt} (valid : s.mem LENW ≠ 0)
    (run : Block code (guardStart s) t) : Block (guarded code) s t := by
  have addr : 0x1200 ≤ NativePass.elf - 1 ∧ NativePass.elf - 1 < Resource.memoryEnd := by decide
  have len : 0x1200 ≤ LENW ∧ LENW < Resource.memoryEnd := by decide
  have enter : (guardStart s).regs 8 = 0 := by
    change 1 - s.mem LENW = 0
    omega
  unfold guarded
  iterate 7 (apply prepend; first | exact addr | exact len | trivial)
  exact Block.ifz_z enter run

/-- No premise on the old ELF cursor, staging result or rename outcome.
`valid` means only that the Form cursor passes the native entry test. -/
theorem guarded_failure {s t : MSt} (valid : s.mem LENW ≠ 0)
    (bad : NativeFailure (guardStart s) t) :
    Block (guarded body) s t ∧ t.mem (NativeElf.base-1) = 0 ∧
    ∀ size prior stage r, NativePublication.finish t.mem size prior stage r = (false, prior) := by
  obtain ⟨run,keep⟩ := bad.skip_package NativeElf.package
  have clear : t.mem (NativeElf.base-1) = 0 := keep
  refine ⟨guard_enter valid ?_,clear,?_⟩
  · rw [body_eq]; exact run
  · intro size prior stage r
    rw [NativePublication.finish,ite_eq_right]
    intro guards
    have lo := guards.2.1
    rw [clear] at lo
    exact Nat.not_lt_zero _ lo

private theorem reject_large (OUT payload table maxRecords : Nat) (lp : Stmt) (s : MSt)
    (len : 0x1200 ≤ OUT-1 ∧ OUT-1 < Resource.memoryEnd) (over : OUT + 4 * maxRecords < s.mem (OUT-1)) :
    ∃ t, Run (NativePass.wrapAt OUT payload table maxRecords lp) s t ∧ t.mem = s.mem ∧ t.regs 12 ≠ 0 := by
  have nz : s.mem (OUT-1) - OUT - 4 * maxRecords ≠ 0 := by omega
  unfold NativePass.wrapAt
  exact ⟨_, .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic trivial) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic len) <|
    .seq (.basic trivial) <| .seq (.basic trivial) <| .seq (.basic trivial) <|
    .ifz_nz nz (.seq (.basic trivial) (.basic trivial)), rfl, Nat.one_ne_zero⟩

/-- A concrete first-pass failure requiring no execution or frame hypotheses:
the record span is rejected before even the first record is read. -/
theorem guarded_oversize {s : MSt} (over : OUT + 4 * NativePass.maxRecords < s.mem LENW) :
    ∃ t, Block (guarded body) s t ∧ t.mem (NativeElf.base-1) = 0 ∧
      ∀ size prior stage r, NativePublication.finish t.mem size prior stage r = (false, prior) := by
  obtain ⟨t,run,mem,nz⟩ := reject_large OUT NativePass.payload NativePass.table
    NativePass.maxRecords (NativePass.tramp NativePass.body)
    (save (guardStart s)) (by decide) over
  refine ⟨t,guarded_failure (by omega) ⟨t,?_,?_,.inl ⟨nz,rfl⟩⟩⟩
  · rw [NativePass.generated]; exact run.block
  · intro a _ _; exact congrFun mem a

end FormLang.Stage2.NativeBootstrap
