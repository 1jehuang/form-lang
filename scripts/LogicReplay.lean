import FormLang.Stage2.LogicLedger
import Lean.Elab.Deriving.FromToJson
import Lean.Elab.Deriving.ToExpr

/-!
Independent replay of the library's logic jobs, not a proof of either guest.
Each JSON file contains one ordered module of name-resolved claims, directives
and RV64 word frames. No label, Lean identifier or proof term comes from JSON.
-/
namespace LogicReplay
open FormLang.Stage2 LogicCheck LogicLedger

deriving instance Lean.FromJson for Expr

private structure Request where
  name : Nat
  claim : Statement
  frame : Frame
  uses : List Nat
  inductOn : Option Nat
  deriving Lean.FromJson

-- Guess labels by walking the expected syntax and the published addresses
-- together. The checker, not this walk, validates tags, sharing and indices.
-- In particular, specialize every row from the *claimed* binder body.
private def children (w : Frame) (p : Nat) (f : Formula) : Certificate :=
  match triple w p, f with
  | some (_,a,b), .imp x y | some (_,a,b), .conj x y => [(a,x), (b,y)]
  | some (_,a,_), .indexed name _ => [(a,.atom name)]
  | some (_,t,n), .all body =>
    (List.range (min n w.length)).filterMap fun i =>
      (word w (t+i)).map fun q => (q,body.specialize (i+1))
  | _, _ => []

-- At most two edges per visited triple plus one per published table cell.
-- Keep just the first label at a shared address. An inconsistent later use
-- will fail nodeOK at its parent.
private def collect (w : Frame) : Nat → Certificate → Certificate → Certificate
  | _, [], done => done
  | 0, _, _ => []
  | fuel+1, (p,f) :: rest, done =>
    if (done.lookup p).isSome then collect w fuel rest done
    else collect w fuel (children w p f ++ rest) ((p,f) :: done)

private def witness (earlier : Earlier) (r : Request) : Certificate :=
  let goal := match r.inductOn with
    | some x => some (obligations x r.claim)
    | none => (addUses earlier r.claim r.uses).map (translate .original)
  match r.frame[1]?, goal with
  | some root, some f => collect r.frame r.frame.length [(root,f)] []
  | _, _ => []

private def jobs (earlier : Earlier) : List Request → List Job
  | [] => []
  | r :: rest =>
    ⟨r.name, r.claim, r.frame, witness earlier r, r.uses, r.inductOn⟩ ::
      jobs ((r.name,r.claim) :: earlier) rest

deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Body
deriving instance Lean.ToExpr for Formula
deriving instance Lean.ToExpr for Job

-- Reify the actual list, including its labels. Checking this application
-- forces kernel conversion of checkModule on that list to true, independently
-- of the executable Boolean verdict. The remaining binders quantify over
-- every index type (even empty), interpretation, ledger assignment and job.
open Lean in
private def proof (js : List Job) : Lean.Expr :=
  let u := mkLevelParam `u
  let rflTrue := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``true)
  mkLambda `ι .implicit (mkSort (.succ u))
    (mkApp3 (mkConst ``module_sound [u]) (mkBVar 0) (toExpr js) rflTrue)

def replay (env : Lean.Environment) (path : String) : IO Bool := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile path))
  let js := jobs [] (← IO.ofExcept (Lean.fromJson? json))
  if js.isEmpty then throw (IO.userError "empty logic module")
  let ok := checkModule js
  match ok, Lean.Kernel.check env {} (proof js) with
  | true, .ok _ | false, .error (.appTypeMismatch ..) => pure ()
  | _, _ => throw (IO.userError s!"{path}: unexpected kernel result for module_sound")
  let raw := js.all (fun j => check j.frame)
  let ids := String.intercalate " " (js.map fun j => toString j.name)
  IO.println s!"{if ok then "ok" else "reject"} {if raw then "raw-ok" else "raw-reject"} {ids}"
  return ok

end LogicReplay

def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then throw (IO.userError "usage: lake env lean --run scripts/LogicReplay.lean MODULE ...")
  let env ← Lean.importModules #[{module := `FormLang.Stage2.LogicLedger}] {}
  let mut status := 0
  for path in paths do
    unless ← LogicReplay.replay env path do status := 1
  return status
