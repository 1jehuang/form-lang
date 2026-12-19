import FormLang.KernelLevelFrame
import FormLang.KernelLevelRamOps

/-!
Generate adversarial RV64 fixtures, not another wire decoder. The wire
verdict and successful globals/pools are checked by `Frame.check`. Compute
RAM directly with the metered blocks, including temporary/cache writes on
paths which never reach a commit. The final two stack stores in a binary
example are the last `level_keep` values, not an abstract rollback.
-/
open FormLang.KernelLevel FormLang.KernelLevel.Ram

private def segment (args : List Nat) : Wire := (args ++ [1063]).map (0, ·)

private def decl (args : List Nat) : Wire :=
  segment (args ++ [1060]) ++ segment args ++ [(7,0)]

private def words (m : Mem) (start n : Nat) : List Nat :=
  (List.range n).map fun i => load m (start+i)

private def flatten (pairs : Wire) := pairs.flatMap fun p => [p.1, p.2]

private def ensure (test : Bool) (what : String) : IO Unit :=
  unless test do throw (IO.userError what)

private def success : Mem × Option Nat → IO (Mem × Nat)
  | (m, some p) => pure (m, p)
  | (_, none) => throw (IO.userError "unexpected RAM refusal")

private def emit (name : String) (wire : Wire) (m : Mem) (fields : List Frame.Cell)
    (accept : Bool) : IO Unit := do
  let tableWords := load m 9915 - 16760144
  match Frame.check wire with
  | none => ensure (!accept) s!"{name}: model refused a positive frame"
  | some s =>
    ensure (accept && s.globals == fields) s!"{name}: model globals/verdict"
    ensure (words m 16760144 tableWords == s.pool.flatMap (fun t => List.ofFn t.word))
      s!"{name}: flat and abstract pools differ"
  IO.println name
  for row in [flatten wire, flatten fields, words m 9911 5, words m 16760000 (144 + tableWords)] do
    IO.println (String.intercalate " " (row.map toString))

private def capacity (start : Mem) : IO Unit := do
  let (first, base) ← success (parameter start 0 80)
  ensure (base == address 0 && (parameter start 0 79).2.isNone) "initial 80-unit precharge"
  let (second, one) ← success (successor first base 17120)
  let legacy : Wire := [(0,1),(0,0),(7,0)]
  -- A malformed interruption does not undo the *earlier* RAM operations.
  let kept := store second 16760000 one
  emit "interrupted" (legacy ++ [(0,1056),(0,1060),(2,1)]) kept [(0,1)] false
  emit "forged-pointer" (legacy ++ [(0,1056),(0,1060),(0,address 0)]) kept [(0,1)] false
  let mut m := second
  for i in [1:212] do
    let (next, p) ← success (successor m (address i) 17120)
    ensure (p == address (i+1)) "non-contiguous successor allocation"
    m := next
  ensure (load m 9915 == address 213 && (parameter m 0 0).2 == some base) "full cache hit"
  -- Earlier tables differ at zero, so 212 + 80 comparisons after the fee.
  let input := lift m (address 211)
  let (hit, p) ← success (execute input 372)
  ensure (p == address 212 && required input == 372 && (lookup input 372).left == 0 &&
    (execute input 371).2.isNone) "last slot or exact search budget"
  let (body, _) ← success (successor hit (address 210) 17120)
  let committed := store body 16760000 (address 210)
  let chain := fun n => 1056 :: List.replicate n 1060
  let full := decl (chain 210)
  let row := (address 210, address 211)
  emit "full-hit" (full ++ full) committed [row, row] true
  -- All 213 entries differ at offset zero. The type of the next target
  -- needs slot 214, although its value can still hit the last legal slot.
  let (miss, noRoom) := successor committed p 293
  ensure (noRoom.isNone && required miss == 293) "full successor miss"
  emit "full-new" (full ++ decl (chain 211)) (store miss 16760000 p) [row] false
  let (varMiss, noCache) := parameter committed 1 17120
  ensure (noCache.isNone && load varMiss 9912 == 0) "published a failed variable cache entry"
  emit "full-variable" (full ++ decl [1057]) varMiss [row] false

/-- With z: `imax(imax(imax(z,u),v),w)`. Without: `imax(imax(u,v),w)`.
Only a positive z when u,v,w are also positive can add an arm. -/
private def masked (start : Mem) (withZ : Bool) : IO (Mem × Frame.Cell) := do
  let first : Param := if withZ then 3 else 0
  let rest : List Param := if withZ then [0,1,2] else [1,2]
  let mut (m, p) ← success (parameter start first 17120)
  let mut t := Table.param first
  for j in rest do
    let (next, _) ← success (parameter m j 17120)
    t := Table.join .imax t (.param j)
    (m, p) ← success (execute (prepare next t) 17120)
  let (target, q) ← success (successor m p 17120)
  let (typed, _) ← success (successor target q 17120)
  let (body, again) ← success (successor typed p 17120)
  ensure (again == q) "recomputed type did not hit"
  return (store (store body 16760000 p) 16760001 (load body 9913), (p,q))

private def lastWord (start : Mem) : IO Unit := do
  let b := [1056,1057,1062,1058,1062]
  let a := [1059,1056,1062,1057,1062,1058,1062]
  let (m, left) ← masked start false
  let (r, right) ← masked m true
  let offsets := (List.range 80).filter fun q => load r (left.1+q) != load r (right.1+q)
  ensure (offsets == [79]) "fixture must differ only at the very last offset"
  let trial := lookup (lift r right.1) 17120
  ensure (trial.attempts.any fun t => t.p == left.2 && t.words == 80 && t.different)
    "search missed the final arm difference"
  let valid := decl b ++ decl a
  emit "last-word" valid r [left, right] true
  let mismatch := segment (b ++ [1060]) ++ segment a ++ [(7,0)]
  emit "last-word-swap" (valid ++ mismatch) r [left, right] false

def main : IO Unit := do
  let poison := 2^64-1
  let stale := fill ({} : Mem) 9911 (fun _ _ => poison) 5
  let dirty := (List.range 17216).foldl (fun m i => store m (16760000+i) poison) stale
  let start := boot dirty
  capacity start
  lastWord start
