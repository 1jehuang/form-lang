import FormLang.KernelLevel

/-! Generate one RV64 regression frame and its expected scalar and RAM fields
by executing the checked model. See `test-kernel-level.py`. -/
open FormLang.KernelLevel

private def segment (args : List Nat) : Wire := (args ++ [1063]).map (0, ·)

private def casesToCheck : List (List Nat × List Nat) :=
  let u := 1056
  let v := 1057
  let w := 1058
  let z := 1059
  let succ := 1060
  let join := 1061
  let imax := 1062
  [([u,v,w,imax,imax], [u,v,join,w,imax]),
   ([z,u,join], [u,z,join]),
   ([1055,z,imax], [1055,z,imax]),
   ([z,1026,imax], [1026,z,join]),
   ([u,v,join,succ], [v,succ,u,succ,join]),
   ([w,w,join], [1024,w,imax]),
   ([z,1024,imax], [1024]),
   ([1055,succ,v,join], [v,1055,succ,join])]

def main : IO Unit := do
  let mut pool : Pool := []
  let mut pairs : Wire := []
  let mut fields : List Nat := []
  for (lhs, rhs) in casesToCheck do
    -- def d : Sort (succ lhs) := Sort rhs
    let target := segment (lhs ++ [1060])
    let witness := segment rhs
    let some (tmp, a, _) := run pool target | throw (IO.userError "bad target")
    let some (next, c, d) := run tmp witness | throw (IO.userError "bad witness")
    unless a = d do throw (IO.userError "level conversion failed")
    pool := next
    pairs := pairs ++ target ++ witness ++ [(7,0)]
    fields := fields ++ [c, a]
  let cache := List.ofFn fun i : Param => address (pool.idxOf (.param i))
  for row in [pairs.flatMap (fun p => [p.1, p.2]), fields, cache ++ [address pool.length],
              pool.flatMap (fun t => List.ofFn t.word)] do
    IO.println (String.intercalate " " (row.map toString))
