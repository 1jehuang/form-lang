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

-- Names shared across the frame. Instantiate earlier polymorphic globals at
-- precisely these parameters, never a sample level or a fresh metavariable.
private def universeNames : List Name := [`u, `v, `w, `z]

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
    name := globalName index, type, value,
    levelParams := if type.hasLevelParam || value.hasLevelParam then universeNames else [],
    hints := .abbrev, safety := .safe }
  checked (env.addDeclCore 100000000 8192 decl none (doCheck := true))

private def replay (empty : Environment) (data : ByteArray) :
    Except (Nat × String) (Nat × Nat × Environment) := do
  if data.size < 8 then throw (1, "frame")
  let count := word data 0
  if count == 0 || count > 524288 || data.size != 8 + 16 * count then throw (1, "frame")
  let mut env := empty
  let mut globals := 0
  let mut proofs := 0
  let mut levels : Array Level := #[]
  let mut steps := 0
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
    if op > 8 then throw (index, "opcode")
    -- The verified proof driver consumes only 0..8. Extended universes
    -- are contiguous groups of Sort operands, never new driver actions.
    let level := op == 0 && 1024 <= arg && arg <= 1063
    if !level && !levels.isEmpty then throw (index, "interrupted level")
    if level then
      steps := steps + 1
      if steps > 256 then throw (index, "level size")
    let (op, arg) := if !level then (op, arg) else if arg < 1056 then (10, arg-1024)
      else if arg < 1060 then (11, arg-1056) else (arg-1048, 0)
    match op with
    | 0 =>
      if arg > 31 then throw (index, "universe")
      stack := stack.push (mkSort (Level.ofNat arg))
    | 1 =>
      if arg == 0 || arg > binders.size then throw (index, "local")
      stack := stack.push (mkBVar (arg - 1))
    | 2 =>
      if arg == 0 || arg > globals then throw (index, "global")
      let some prev := env.find? (globalName arg) | throw (index, "missing global")
      stack := stack.push (mkConst prev.name (prev.levelParams.map Level.param))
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
    | 10 | 11 =>
      if levels.size >= 64 then throw (index, "level stack")
      if op == 10 then
        if arg > 31 then throw (index, "universe")
        levels := levels.push (Level.ofNat arg)
      else
        let some n := universeNames[arg]? | throw (index, "level parameter")
        levels := levels.push (.param n)
    | 12 =>
      let some l := levels.back? | throw (index, "level successor")
      levels := levels.pop.push (.succ l)
    | 13 | 14 =>
      if levels.size < 2 then throw (index, "binary level")
      let a := levels[levels.size - 2]!
      let b := levels.back!
      levels := levels.pop.pop.push (if op == 13 then .max a b else .imax a b)
    | 15 =>
      if levels.size != 1 then throw (index, "sort")
      stack := stack.push (mkSort levels.back!)
      levels := #[]
      steps := 0
    | _ => throw (index, "opcode")
  if !levels.isEmpty then throw (globals + 1, "unfinished level")
  if globals == 0 || !binders.isEmpty || !stack.isEmpty then throw (globals + 1, "unfinished")
  return (globals, proofs, env)

/- External reference adapter for scripts/PortProof.form. A parameter represents
one *instance* from the checked Lean environment, not an axiom installed in
Form. Ordinary Form terms must prove the generalized statement. The separate
--match step checks all parameters and the proof syntax, not just the type or
proof irrelevance. No native build, kernel or user program loads an olean. -/
private structure Dependency where
  arg : Expr
  domain : Expr
  description : String

private structure Context where
  args : Array Dependency := #[]
  ids : Std.HashMap Expr Nat := {}
  remaining : Nat := 65536

private abbrev Choices := Std.HashSet Expr

private def token (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toUTF8 do
    if 33 ≤ c && c ≤ 126 && c != 37 then out := out.push (Char.ofNat c.toNat)
    else out := out ++ "%" ++ toString c.toNat ++ "%"
  return out

private partial def level (l : Level) : Except String String := do
  if let some n := l.toNat then
    unless n ≤ 31 do throw "universe exceeds literal limit"
    return toString n
  match l with
  | .param n =>
    unless universeNames.contains n do throw "unbound universe"
    return n.toString
  | .succ a => return s!"succ({← level a})"
  | .max a b => return s!"max({← level a},{← level b})"
  | .imax a b => return s!"imax({← level a},{← level b})"
  | _ => throw "invalid universe"

private def delta? (env : Environment) (e : Expr) : Option Expr := do
  let .const n ls := e | none
  let some (.defnInfo d) := env.find? n | none
  if d.safety != .safe || d.levelParams.length != ls.length then none
  else some (d.value.instantiateLevelParams d.levelParams ls)

private def varId (i : Nat) : FVarId := ⟨.num `arg i⟩

-- Reify a primitive projection as a closed function of the record parameters
-- and the record. Its type is checked in the original environment. No Form
-- projection rule or untyped choice of a result type is required.
private def liftProjection (env : Environment) (scope : Array Expr) (name : Name)
    (idx : Nat) (x : Expr) : Except String (Expr × Array Expr) := do
  let mut ctx : LocalContext := {}
  let mut xs := #[]
  for domain in scope, i in [:scope.size] do
    let v : FVarId := ⟨.num `local i⟩
    ctx := ctx.mkLocalDecl v v.name (domain.instantiateRev xs)
    xs := xs.push (mkFVar v)
  let ty ← checked (Kernel.check env ctx (x.instantiateRev xs))
  let ty ← checked (Kernel.whnf env ctx ty)
  let .const n us := ty.getAppFn | throw "unknown projection type"
  let some (.inductInfo info) := env.find? n | throw "not a record"
  let count := info.numParams
  unless name == n && ty.getAppNumArgs == count && !info.isUnsafe do throw "indexed projection"
  let mut domains := #[]
  let mut record := ty.getAppFn
  let mut pi := info.type.instantiateLevelParams info.levelParams us
  for i in [:count] do
    unless pi.isForall do throw "projection parameters"
    domains := domains.push pi.bindingDomain!
    pi := pi.bindingBody!
    record := mkApp record (mkBVar (count - 1 - i))
  let mut fn := mkLambda `x .default record (.proj name idx (mkBVar 0))
  for d in domains.reverse do fn := mkLambda `p .default d fn
  return (fn, (ty.abstract xs).getAppArgs)

-- Keep constants opaque unless conversion actually needs a definition. The
-- translation is expressed as open syntax with one fresh variable per slot;
-- only the emitter below assigns PF1 tokens to these variables.
private partial def translate (env : Environment) (root : Name) (unfolds : Choices)
    (scope : Array Expr) (e : Expr) : StateT Context (Except String) Expr := do
  let n := (← get).remaining
  if n == 0 then throw "expression budget"
  modify fun s => {s with remaining := n-1}
  let visit := translate env root unfolds
  let param := fun (arg : Expr) (type : Expr) (description : String) => do
    if let some i := (← get).ids[arg]? then return mkFVar (varId i)
    let domain ← visit #[] type
    let i := (← get).args.size
    if i ≥ 1024 then throw "too many external dependencies"
    modify fun s => {s with ids := s.ids.insert arg i, args := s.args.push ⟨arg, domain, description⟩}
    return mkFVar (varId i)
  match e with
  | .mdata _ t => visit scope t
  | .letE _ _ v b _ => visit scope (b.instantiate1 v)
  | .sort u => return mkSort u.normalize
  | .bvar _ => return e
  | .app f x => return mkApp (← visit scope f) (← visit scope x)
  | .lam _ a b _ => return mkLambda `x .default (← visit scope a) (← visit (scope.push a) b)
  | .forallE _ a b _ => return mkForall `x .default (← visit scope a) (← visit (scope.push a) b)
  | .mvar .. | .fvar .. => throw "open expression"
  | .proj name idx x =>
    let (fn, params) ← ofExcept (liftProjection env scope name idx x)
    let type ← ofExcept (checked (Kernel.check env {} fn))
    let f ← param fn type s!"proj:{token name.toString}:{idx}"
    return mkApp (mkAppN f (← params.mapM (visit scope))) (← visit scope x)
  | .const name ls =>
    if name == root then throw "circular reference"
    if unfolds.contains e then
      let some d := delta? env e | throw "missing definition"
      return ← visit #[] d
    let some ci := env.find? name | throw s!"missing {name}"
    if ci.isUnsafe || ls.length != ci.levelParams.length then throw s!"unsafe or malformed {name}"
    let us ← ls.mapM (fun u => ofExcept (level u.normalize))
    let suffix := if us.isEmpty then "" else "@" ++ String.intercalate "." us
    param e (ci.instantiateTypeLevelParams ls) (token name.toString ++ suffix)
  | .lit (.natVal k) => param e (mkConst ``Nat) s!"nat:{k}"
  | .lit (.strVal s) => param e (mkConst ``String) ("str:" ++ token s)

private structure Root where
  decl : TheoremVal
  args : Array Dependency
  goal : Expr
  proof : Expr
  text : String

-- Find the first type mismatch in a fully opaque telescope. Looking only
-- at disagreeing heads avoids eagerly copying whole kernel definitions.
-- This is an extraction heuristic, never a conversion rule in either kernel.
private partial def heads (env : Environment) (ctx : LocalContext) (args : Array Dependency)
    (a b : Expr) (fuel : Nat := 32) : List Expr := Id.run do
  if fuel == 0 || a == b then return []
  let norm := fun (x : Expr) => if x.hasLooseBVars then x.headBeta else
    (Kernel.whnf env ctx x).toOption.getD x
  let x := norm a
  let y := norm b
  if x == y then return []
  let candidate := fun (t : Expr) => do
    let .fvar ⟨.num `arg i⟩ := t.getAppFn | none
    let dep ← args[i]?
    let _ ← delta? env dep.arg
    some dep.arg
  if x.getAppFn == y.getAppFn && x.isApp && x.getAppNumArgs == y.getAppNumArgs then
    for u in x.getAppArgs, v in y.getAppArgs do
      let ds : List Expr := heads env ctx args u v (fuel-1)
      if !ds.isEmpty then return ds
  if (x.isForall && y.isForall) || (x.isLambda && y.isLambda) then
    let ds := heads env ctx args x.bindingDomain! y.bindingDomain! (fuel-1)
    if !ds.isEmpty then return ds
    return heads env ctx args x.bindingBody! y.bindingBody! (fuel-1)
  return [x, y].filterMap candidate

private def needed (env : Environment) (r : Root) : List Expr := Id.run do
  let inspect := fun (ex : Kernel.Exception) => match ex with
    | .appTypeMismatch _ ctx _ fn arg =>
      let ty := (Kernel.whnf env ctx fn).toOption.getD fn
      if ty.isForall then heads env ctx r.args ty.bindingDomain! arg else []
    | .funExpected _ ctx (.app f _) =>
      let ty := (Kernel.check env ctx f).toOption.getD f
      heads env ctx r.args ty (mkSort 0)
    | .typeExpected _ ctx t =>
      let ty := (Kernel.check env ctx t).toOption.getD t
      heads env ctx r.args ty (mkSort 0)
    | _ => []
  let mut ctx : LocalContext := {}
  for d in r.args, i in [:r.args.size] do
    if let .error ex := Kernel.check env ctx d.domain then return inspect ex
    ctx := ctx.mkLocalDecl (varId i) `d d.domain
  if let .error ex := Kernel.check env ctx r.goal then return inspect ex
  match Kernel.check env ctx r.proof with
  | .error ex => return inspect ex
  | .ok ty =>
    if let .ok true := Kernel.isDefEq env ctx ty r.goal then return []
    return heads env ctx r.args ty r.goal

private partial def packet (e : Expr) : Except String String := do
  match e with
  | .sort l => return (if l.hasParam then "u " else "s ") ++ (← level l)
  | .bvar i => return s!"b {i}"
  | .fvar ⟨.num `arg i⟩ => return s!"c {i}"
  | .app f x => return s!"a {← packet f} {← packet x}"
  | .lam _ a b _ => return s!"f {← packet a} {← packet b}"
  | .forallE _ a b _ => return s!"p {← packet a} {← packet b}"
  | _ => throw "unexpected PF1 expression"

private def encode (env : Environment) (t : TheoremVal) (i : Nat) : Except String Root := do
  -- Alpha-rename, without grounding, all parameters of the original theorem.
  unless t.levelParams.length ≤ universeNames.length do throw "too many universes"
  let names := universeNames.take t.levelParams.length
  let subst := fun (e : Expr) => e.instantiateLevelParams t.levelParams (names.map Level.param)
  let t := {t with type := subst t.type, value := subst t.value, levelParams := names}
  let mut unfolds : Choices := {}
  for _ in [:16] do
    let (goal, st) ← translate env t.name unfolds #[] t.type {}
    let (proof, st) ← translate env t.name unfolds #[] t.value st
    let r : Root := ⟨t, st.args, goal, proof, ""⟩
    let ds := needed env r
    if ds.isEmpty then
      let last := String.ofList (t.name.toString.toList.reverse.takeWhile
        (fun c => c.toNat < 128 && c.isAlphanum)).reverse
      let ident := s!"T{i}_" ++ (last.take 32).toString
      let mut text := s!"theorem {ident} {token t.name.toString} {st.args.size}\n"
      for dep in st.args do text := text ++ s!"dep {dep.description} {← packet dep.domain}\n"
      return { r with text := text ++ s!"target {← packet goal}\nproof {← packet proof}\nend\n" }
    for d in ds do unfolds := unfolds.insert d
  throw "conversion budget"

-- Compare the *open* translated syntax, including the actual witness and
-- parameter order, before restoring any constants. Expression equality here
-- ignores binder names and binder metadata, not proof arguments. Check the
-- closed application as well, using the original arguments in the exact order.
private def specialize (env : Environment) (r : Root) (decl : ConstantInfo) : Except String Unit := do
  let some witness := decl.value? | throw "missing imported witness"
  let mut goal := decl.type
  let mut proof := witness
  let mut xs := #[]
  for dep in r.args, i in [:r.args.size] do
    unless goal.isForall && proof.isLambda do throw "missing parameter"
    unless dep.domain == goal.bindingDomain!.instantiateRev xs &&
           dep.domain == proof.bindingDomain!.instantiateRev xs do
      throw s!"different interface at {dep.description}"
    goal := goal.bindingBody!
    proof := proof.bindingBody!
    xs := xs.push (mkFVar (varId i))
  unless goal.instantiateRev xs == r.goal do throw "different statement"
  unless proof.instantiateRev xs == r.proof do throw "different witness"
  let applied := mkAppN witness (r.args.map (·.arg))
  let inferred ← checked (Kernel.check env {} applied)
  unless ← checked (Kernel.isDefEq env {} inferred r.decl.type) do throw "specialization type"

private def port (empty : Environment) (mod : Name) (frame : Option String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {}
  let some idx := env.getModuleIdx? mod | throw (IO.userError "missing module")
  let mut roots := #[]
  let mut wire := "PF1\n"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let some c := env.find? n | throw (IO.userError s!"missing declaration {n}")
    if let .thmInfo t := c then
      match encode env t roots.size with
      | .ok r =>
        roots := roots.push r
        wire := wire ++ r.text
        if wire.utf8ByteSize > 1048576 then throw (IO.userError "module too large")
      | .error e => throw (IO.userError s!"{n}: {e}")
  if roots.isEmpty then throw (IO.userError "no theorems")
  let some path := frame | IO.print wire; return 0
  match replay empty (← IO.FS.readBinFile path) with
  | .error (i, msg) => throw (IO.userError s!"reject {i} {msg}")
  | .ok (count, proofs, native) =>
    unless count == roots.size && proofs == count do throw (IO.userError "different inventory")
    let mut deps := 0
    for root in roots, i in [:roots.size] do
      let some row := native.find? (globalName (i+1)) | throw (IO.userError "missing replay")
      if let .error err := specialize env root row then
        throw (IO.userError s!"{root.decl.name}: {err}")
      deps := deps + root.args.size
    IO.println s!"matched {count} theorems {deps} typed parameters {mod}"
    return 0

end TermReplay

-- One verdict per file. A failure never populates another file's environment.
def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then throw (IO.userError "usage: lean --run scripts/TermReplay.lean FRAME ...")
  let empty ← mkEmptyEnvironment 0
  if let ["--extract", mod] := paths then return ← TermReplay.port empty mod.toName none
  if let ["--match", mod, frame] := paths then return ← TermReplay.port empty mod.toName (some frame)
  let mut status := 0
  for path in paths do
    match TermReplay.replay empty (← IO.FS.readBinFile path) with
    | .ok (count, proofs, _) => IO.println s!"ok {count} {proofs}"
    | .error (index, reason) =>
      IO.println s!"reject {index} {reason}"
      status := 1
  return status
