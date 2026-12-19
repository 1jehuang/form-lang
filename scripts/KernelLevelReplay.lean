import FormLang.KernelLevelFrame

/-! Generate RV64 regression frames and their expected scalar and RAM fields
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

private def printRow (row : List Nat) : IO Unit :=
  IO.println (String.intercalate " " (row.map toString))

private def flatten (pairs : Wire) := pairs.flatMap (fun p => [p.1, p.2])

def main : IO Unit := do
  let base := casesToCheck.flatMap fun (lhs, rhs) =>
    segment (lhs ++ [1060]) ++ segment rhs ++ [(7,0)]
  let lhs := casesToCheck.head!.1
  -- Repeat the first conversion through a previous slot, then use globals
  -- as *both* target and body. Include the legacy literal encoding too.
  let pairs := base ++ segment (lhs ++ [1060]) ++ [(2,1),(7,0)] ++
    segment (lhs ++ [1060,1060]) ++ segment (lhs ++ [1060]) ++ [(7,0)] ++
    [(2,10),(2,9),(7,0), (0,1),(0,0),(7,0), (0,1),(2,12),(7,0)]
  let some s := Frame.check pairs | throw (IO.userError "flat declaration frame refused")
  let cache := List.ofFn fun i : Param => address (s.pool.idxOf (.param i))
  for row in [flatten pairs, flatten s.globals, cache ++ [address s.pool.length],
              s.pool.flatMap (fun t => List.ofFn t.word)] do
    printRow row
  -- None of these tails can add an entry to the pool. Verify both the
  -- failure decision and the earlier committed fields in the same guest.
  let tails : List Wire := [
    [(2,10),(2,9),(8,0)],     -- valid definition, but not a proof
    [(2,9),(2,10),(7,0)],     -- wrong inferred type
    [(0,1),(2,0),(7,0)],      -- invalid index
    [(0,1),(2,14),(7,0)],     -- forward reference
    [(0,1056),(2,9),(7,0)],   -- global interrupts a level
    [(0,1),(0,0),(7,1)],      -- nonzero commit operand
    [(2,10),(2,9)]]           -- unfinished
  for extra in tails do
    if (Frame.check (pairs ++ extra)).isSome then throw (IO.userError "accepted invalid tail")
    printRow (flatten extra)
