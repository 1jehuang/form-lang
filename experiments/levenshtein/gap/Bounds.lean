import FormLang.Experiments.MyersGap
import FormLang.Experiments.MyersOracle
import FormLang.Experiments.MyersEncoding

open FormLang.MyersGap

private def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "invalid count")
  return n

private def row (label : String) (width count : Nat) (work : Nat → Nat → Nat)
    (xs : List Pair) : IO Unit := do
  let units := required work xs
  let some cert := certify units width count | throw (IO.userError s!"{label}: impossible trace")
  let fixed := oriented work (fun _ => false) xs
  let some fixedCert := certify fixed width count | throw (IO.userError s!"{label}: wrong orientation")
  IO.println s!"{label} {units} {cert.minimum} {cert.slack} {fixedCert.minimum}"

def main (args : List String) : IO Unit := do
  let [file, steps, handoffs] := args | throw (IO.userError "expected lengths file and counts")
  let lengths ← (← IO.FS.lines file).toList.mapM number
  let xs := pairs lengths
  let s ← number steps
  let h ← number handoffs
  row "steps" 256 s bits xs
  row "handoffs" 4 h carries xs
  row "joint" 256 (s+h) combined xs
  -- Milli-points, calibrated on the 750-byte, four-stream probe. These
  -- weights are empirical; only the arithmetic capacity bound is proved.
  row "weighted" 256 (3252*s + 1782*h) (fun a b => 3252*bits a b + 1782*64*carries a b) xs
