import Lean
import FormLang.Backend.X64TsoCfgGpAlloc

/-! Allocation, fences and GP-relative lowering on a store-then-load body. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.AllocRegression
open Isa Sys.Tso Control.Fence

def prog : List Control.Instr :=
  [.effect (.basic (.li 1 6)), .effect (.basic (.st 1 1)),
   .effect (.basic (.li 2 7)), .effect (.basic (.ld 3 2))]

example : prog.all Homes.checked = true := rfl
def code := lower (place (prog.map Homes.assign))
/-- Source r2 is homed to RDX (2), source r3 to RCX (1); the load uses
`lea T,[GP+8*rdx]; mov rcx,[T]` after an MFENCE. -/
example : code.contains (.leaS T GP 2) = true := by decide +kernel
example : code.contains (.ld 1 T) = true := by decide +kernel
example : code.contains .mfence = true := by decide +kernel
example : (Fenced.emit (prog.map Homes.assign)).isSome = true := by decide +kernel
/-- Control: register 13 has no home and the program is rejected. -/
example : Homes.checked (.effect (.basic (.li 13 0))) = false := rfl
example : (Homes.allocate ⟨[⟨prog,0,fun _ => 0,[]⟩],fun _ => 0⟩).cpus.all
  (fun u => u.image.all clean) = true := by decide +kernel

/-- ADD under homes: r2 := r1 + r0 lowers to `lea rdx,[rsi+rdi]`, then the
computed address feeds `lea T,[GP+8*rdx]`. -/
def addProg : List Control.Instr :=
  [.effect (.basic (.add 2 1 0)), .effect (.basic (.ld 3 2))]
example : addProg.all Homes.checked = true := rfl
example : (lower (place (addProg.map Homes.assign))).contains (.lea 2 6 7) = true := by decide +kernel
example : (Fenced.emit (addProg.map Homes.assign)).isSome = true := by decide +kernel
/-- Control: ADD with an unhomed operand is rejected. -/
example : Homes.checked (.effect (.basic (.add 2 13 0))) = false := rfl

open Lean in
run_meta do
  for n in #[``Alloc.compile_trace, ``Alloc.observations, ``Alloc.allocate_admitted] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Gp.AllocRegression
