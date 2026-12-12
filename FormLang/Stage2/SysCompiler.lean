import FormLang.Stage2.ValidationSys
import FormLang.Stage2.SysCodegen

/-! The production text-to-image compiler constructed from Sys source.
The parser's accepted-input precondition remains explicit. This construction
changes no emitted instruction and does not claim native syntax rejection. -/
namespace FormLang.Stage2.SysCompiler
open Isa SelfHost
open ValidationSys (thenBlock Code code_seq)

/-- Publish the exclusive output end in the existing compiler I/O ABI. -/
def recordEnd : Sys.Sys Unit :=
  thenBlock (Sys.setImm (Sys.arg 5) (OUT - 1)) (Sys.store (Sys.arg 5) (Sys.arg 9))

def compiler : Sys.Sys Unit :=
  thenBlock ValidationSys.frontend (thenBlock SysCodegen.codegen recordEnd)

theorem compiler_code : Code compiler
    (.seq Front.front (.seq Stage1.stage1 (.seq (.basic (.li 5 (OUT - 1))) (.basic (.st 5 9))))) := by
  apply code_seq ValidationSys.frontend_code
  apply code_seq (show Code SysCodegen.codegen Stage1.stage1 from by
    unfold Code
    exact SysCodegen.codegen_run)
  apply code_seq <;> (unfold Code; intro n; rfl)

/-- Every production stage, including the output cursor store, is Sys-generated.
The compositional proof does not normalize the whole compiler state monad. -/
theorem compiler_gen : Sys.gen compiler =
    .seq Front.front (.seq Stage1.stage1 (.seq (.basic (.li 5 (OUT - 1))) (.basic (.st 5 9)))) :=
  ValidationSys.code_gen compiler_code
end FormLang.Stage2.SysCompiler
