import FormLang.Architecture.BootDispatch
import FormLang.Backend.X64

open FormLang FormLang.Isa FormLang.Sys FormLang.Architecture

-- Keep the unqualified theorem names audited by formboot/test.sh.
theorem retire (peer : Nat) : BootDispatch.pick 0 peer = peer := BootDispatch.retire peer

theorem dispatch_isa (s : MSt) (sep : s.regs 1 ≠ s.regs 0) :
    let code := compile (gen BootDispatch.dispatch)
    ∃ t c, Steps code 0 s code.length t c ∧ BootDispatch.footprint s t :=
  BootDispatch.dispatch_isa s sep

#print axioms dispatch_isa
#print axioms retire
#print axioms BootDispatch.unique
#print axioms BootDispatch.dominates

def main (args : List String) : IO Unit := do
  match Backend.X64.object "form_dispatch" (compile (gen BootDispatch.dispatch)) with
  | .ok obj => IO.FS.writeBinFile args.head! obj
  | .error e => throw (IO.userError e)
