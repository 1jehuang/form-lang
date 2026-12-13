import Lean
import FormLang.Backend.X64TsoCfgGpFence

/-! Fence placement composed with GP-relative lowering: a store followed by a
load to a different word gets an MFENCE before the load's LEA/MOV pair. -/
namespace FormLang.Backend.X64.TsoCfg.Gp.FenceRegression
open Isa Sys.Tso Control.Fence

def prog : List Control.Instr :=
  [.effect (.basic (.li 1 6)), .effect (.basic (.st 1 1)),
   .effect (.basic (.li 2 7)), .effect (.basic (.ld 3 2))]

example : prog.all clean = true := rfl
example : (place prog).all clean = true := Fenced.place_clean rfl
/-- The guard before the load is an MFENCE, lowered ahead of `lea T,[GP+8*r2]`. -/
example : (place prog)[6]? = some (.effect .mfence) := by rfl
example : (lower (place prog)).contains .mfence = true := by decide +kernel
/-- Control: without placement no MFENCE is emitted. -/
example : (lower prog).contains .mfence = false := by decide +kernel

/-- The whole fenced GP-relative image encodes; LEA with SIB index r2 included. -/
example : (Fenced.emit prog).isSome = true := by decide +kernel
/-- Control: an index register of 4 (RSP) is refused, not silently re-encoded. -/
example : (Fenced.emit [.effect (.basic (.ld 3 4))]).isSome = false := by decide +kernel

open Lean in
run_meta do
  for n in #[``Fenced.place_clean, ``Fenced.at_load, ``Fenced.load_drained, ``Fenced.load_bytes] do
    let axs ← collectAxioms n
    for ax in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError m!"unapproved axiom in {n}: {ax}"
    logInfo m!"{n}: {axs}"

end FormLang.Backend.X64.TsoCfg.Gp.FenceRegression
