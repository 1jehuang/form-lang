import FormLang.Stage2.SysValidate

/-! The production compiler is generated from Sys source, including a native
trailing-input check. Zero output length is a valid image; a zero output end
is the failure sentinel. The guard is not a complete arbitrary-byte parser. -/
namespace FormLang.Stage2.SysCompiler
open Isa SelfHost
open ValidationSys (thenBlock Code code_seq)

/-- Publish the exclusive output end in the existing compiler I/O ABI. -/
def recordEnd : Sys.Sys Unit :=
  thenBlock (Sys.setImm (Sys.arg 5) (OUT - 1)) (Sys.store (Sys.arg 5) (Sys.arg 9))

/-- Clear the cursor on rejection so stale output cannot be accepted. -/
def failure : Sys.Sys Unit :=
  thenBlock (Sys.setImm (Sys.arg 5) (OUT - 1))
    (thenBlock (Sys.setImm (Sys.arg 9) 0) (Sys.store (Sys.arg 5) (Sys.arg 9)))

def failureStmt : Stmt :=
  .seq (.basic (.li 5 (OUT - 1))) (.seq (.basic (.li 9 0)) (.basic (.st 5 9)))

def compiler : Sys.Sys Unit :=
  thenBlock SysValidate.checkedFrontend
    (Sys.ifZero (Sys.arg 23) (thenBlock SysCodegen.codegen recordEnd) failure)

private theorem code_if {a b : Sys.Sys Unit} {sa sb : Stmt} (r : Nat)
    (ha : Code a sa) (hb : Code b sb) : Code (Sys.ifZero (Sys.arg r) a b) (.ifz r sa sb) := by
  unfold Code at ha hb ⊢
  intro n
  change (let x := a ⟨n, .skip⟩; let y := b ⟨x.2.next, .skip⟩;
    ((), Sys.Gen.mk y.2.next (.ifz r x.2.code y.2.code))) = ((), Sys.Gen.mk n (.ifz r sa sb))
  rw [ha n]
  dsimp only
  rw [hb n]

theorem compiler_code : Code compiler
    (.seq (.seq Front.front SysValidate.guardStmt)
      (.ifz 23 (.seq Stage1.stage1 (.seq (.basic (.li 5 (OUT - 1))) (.basic (.st 5 9)))) failureStmt)) := by
  apply code_seq SysValidate.checkedFrontend_code
  apply code_if
  · apply code_seq (show Code SysCodegen.codegen Stage1.stage1 from by
      unfold Code
      exact SysCodegen.codegen_run)
    apply code_seq <;> (unfold Code; intro n; rfl)
  · apply code_seq
    · unfold Code; intro n; rfl
    · apply code_seq <;> (unfold Code; intro n; rfl)

/-- Structural proof, without normalization of the complete generator monad. -/
theorem compiler_gen : Sys.gen compiler =
    .seq (.seq Front.front SysValidate.guardStmt)
      (.ifz 23 (.seq Stage1.stage1 (.seq (.basic (.li 5 (OUT - 1))) (.basic (.st 5 9)))) failureStmt) :=
  ValidationSys.code_gen compiler_code
end FormLang.Stage2.SysCompiler
