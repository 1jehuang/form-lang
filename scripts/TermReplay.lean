import Lean.Environment

/-!
Independent audit of hosted `bootstrap/term.form` frames. Each file contains a
little-endian u64 count and exactly that many (opcode, operand) u64 pairs.
There is no source elaboration, supplied typing derivation or normal form here.
This checks these terms in Lean, not the implementation of Form's checker.
In particular Lean also has proof irrelevance and eta conversion.
-/

open Lean

namespace TermReplay

private def word (data : ByteArray) (off : Nat) : Nat :=
  (data.extract off (off + 8)).toUInt64LE!.toNat

private def globalName (n : Nat) : Name := .num `FormTerm n

-- Do not count a resource failure as a successful ill-typing control.
private def checked {α} (result : Except Kernel.Exception α) : Except String α :=
  match result with
  | .ok x => .ok x
  | .error .deterministicTimeout | .error .deepRecursion
  | .error .excessiveMemory | .error .interrupted => .error "resource"
  | .error _ => .error "kernel"

-- Both kinds of globals are transparent in Form. Keep the exact target and
-- witness, including all redexes. Only the checked environment is passed on.
-- The abbrev hint changes delta reduction order, avoiding expensive argument
-- comparisons on Church numerals, not which conversions the kernel accepts.
private def commit (env : Environment) (index : Nat) (isTheorem : Bool)
    (type value : Expr) : Except String Environment := do
  if isTheorem then
    let sort ← checked (Kernel.check env {} type)
    let isProp ← checked (Kernel.isDefEq env {} sort (mkSort .zero))
    unless isProp do throw "proposition"
  let decl := Declaration.defnDecl {
    name := globalName index, levelParams := [], type, value,
    hints := .abbrev, safety := .safe }
  checked (env.addDeclCore 100000000 8192 decl none (doCheck := true))

private def replay (empty : Environment) (data : ByteArray) :
    Except (Nat × String) (Nat × Nat) := do
  if data.size < 8 then throw (1, "frame")
  let count := word data 0
  if count == 0 || count > 524288 || data.size != 8 + 16 * count then throw (1, "frame")
  let mut env := empty
  let mut globals := 0
  let mut proofs := 0
  let mut stack : Array Expr := #[]
  -- An expression below the current floor belongs to an outer scope. It
  -- cannot be consumed inside the binder (which would capture its locals).
  let mut floor := 0
  let mut binders : Array (Nat × Expr) := #[]
  for pc in [:count] do
    let index := globals + 1
    let op := word data (8 + 16 * pc)
    let arg := word data (16 + 16 * pc)
    if stack.size > 212141 then throw (index, "stack")
    if op >= 3 && arg != 0 then throw (index, "operand")
    match op with
    | 0 =>
      if arg > 31 then throw (index, "universe")
      stack := stack.push (mkSort (Level.ofNat arg))
    | 1 =>
      if arg == 0 || arg > binders.size then throw (index, "local")
      stack := stack.push (mkBVar (arg - 1))
    | 2 =>
      if arg == 0 || arg > globals then throw (index, "global")
      stack := stack.push (mkConst (globalName arg))
    | 3 =>
      if stack.size <= floor || binders.size >= 8192 then throw (index, "open")
      binders := binders.push (floor, stack.back!)
      stack := stack.pop
      floor := stack.size
    | 4 | 5 =>
      if binders.isEmpty || stack.size != floor + 1 then throw (index, "close")
      let (outer, domain) := binders.back!
      let body := stack.back!
      let expr := if op == 4 then mkForall `x .default domain body
                  else mkLambda `x .default domain body
      stack := stack.pop.push expr
      binders := binders.pop
      floor := outer
    | 6 =>
      if stack.size < floor + 2 then throw (index, "apply")
      let app := mkApp stack[stack.size - 2]! stack.back!
      stack := stack.pop.pop.push app
    | 7 | 8 =>
      if !binders.isEmpty || stack.size != 2 || globals >= 16384 then throw (index, "commit")
      match commit env index (op == 8) stack[0]! stack[1]! with
      | .error reason => throw (index, reason)
      | .ok next => env := next
      globals := index
      if op == 8 then proofs := proofs + 1
      stack := #[]
    | _ => throw (index, "opcode")
  if globals == 0 || !binders.isEmpty || !stack.isEmpty then throw (globals + 1, "unfinished")
  return (globals, proofs)

end TermReplay

-- One verdict per file. A failure never populates another file's environment.
def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then throw (IO.userError "usage: lean --run scripts/TermReplay.lean FRAME ...")
  let empty ← mkEmptyEnvironment 0
  let mut status := 0
  for path in paths do
    match TermReplay.replay empty (← IO.FS.readBinFile path) with
    | .ok (count, proofs) => IO.println s!"ok {count} {proofs}"
    | .error (index, reason) =>
      IO.println s!"reject {index} {reason}"
      status := 1
  return status
