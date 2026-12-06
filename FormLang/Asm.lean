import FormLang.Isa

/-! `asm!` builds portable Form ISA code. Registers are numeric indices;
branch offsets count instructions relative to the current PC, not bytes.
The block is syntax, not a claim of safety, termination, or optimality. -/
namespace FormLang.Asm

declare_syntax_cat formAsmOp
syntax "li" term:arg "," term:arg : formAsmOp
syntax "add" term:arg "," term:arg "," term:arg : formAsmOp
syntax "sub" term:arg "," term:arg "," term:arg : formAsmOp
syntax "ld" term:arg "," term:arg : formAsmOp
syntax "st" term:arg "," term:arg : formAsmOp
syntax "fence"  : formAsmOp
syntax "bz" term:arg "," term:arg : formAsmOp
syntax "jmp" term:arg : formAsmOp

syntax "asmOp%" formAsmOp : term
syntax "asm!" "{" (formAsmOp ";")* "}" : term
macro_rules
  | `(asmOp% li $a, $b) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.li $a $b))
  | `(asmOp% add $a, $b, $c) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.add $a $b $c))
  | `(asmOp% sub $a, $b, $c) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.sub $a $b $c))
  | `(asmOp% ld $a, $b) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.ld $a $b))
  | `(asmOp% st $a, $b) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.st $a $b))
  | `(asmOp% fence) => `(FormLang.Isa.Instr.basic (FormLang.Isa.Basic.fence))
  | `(asmOp% bz $a, $b) => `(FormLang.Isa.Instr.bz $a $b)
  | `(asmOp% jmp $a) => `(FormLang.Isa.Instr.jmp $a)
  | `(asm! { $[$ops:formAsmOp;]* }) => `(([$[asmOp% $ops],*] : List FormLang.Isa.Instr))

open FormLang.Isa

/-- Double register 0 in place. -/
def twice := asm! { add 0, 0, 0; }

theorem twice_correct (s : MSt) : Steps twice 0 s 1
    { s with regs := upd s.regs 0 (s.regs 0 + s.regs 0) } (mk 1 0 0 0) :=
  Steps.single (i := .basic (.add 0 0 0)) (by rfl)

example : asm! { li 1, 7; st 0, 1; ld 2, 0; sub 2, 2, 1; fence; bz 2, 2; jmp (-1); } =
    [.basic (.li 1 7), .basic (.st 0 1), .basic (.ld 2 0), .basic (.sub 2 2 1),
     .basic .fence, .bz 2 2, .jmp (-1)] := rfl

end FormLang.Asm
