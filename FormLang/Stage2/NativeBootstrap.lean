import FormLang.Stage2.NativePass
import FormLang.Stage2.ValidatedProgram
import FormLang.Stage2.NativeLiteral
import FormLang.Stage2.NativeBranch
import FormLang.Stage2.NativeElf
import FormLang.Stage2.Bootstrap

namespace FormLang.Stage2.NativeBootstrap
open Isa

theorem payload_layout : NativePass.elf = NativeElf.base ∧
    NativePass.payload = NativeElf.payload ∧ NativePass.maxRecords + 1 = NativeElf.maxWords := by
  decide

def compiler := NativePass.compiler Validated.check NativeLiteral.emit
  NativeBranch.codegen NativeElf.package

def program := Sys.gen compiler
def source := toText program ++ "\n"
end FormLang.Stage2.NativeBootstrap
