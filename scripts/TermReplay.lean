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

-- One proposal can recur at many applications and across successive unfoldings.
private abbrev Proposals := Std.HashMap (Expr × Expr) Bool

private structure Context where
  args : Array Dependency := #[]
  -- A dependency may be used at multiple convertible source signatures.
  ids : Std.HashMap (Expr × Expr) Nat := {}
  align : Bool := false
  compact : Bool := false
  proposals : Proposals := {}
  -- The application cache is local to one choice of unfoldings.
  -- Bound both actual translation work and visits as if every use were fresh.
  remaining : Nat := 65536
  applications : Std.HashMap (Nat × Expr) (Expr × Nat) := {}
  expanded : Nat := 0
  weight : Nat := 0
  extraBeta : Nat := 0
  spines : Bool := false
  branches : Bool := false
  indices : Bool := false
  operands : Bool := false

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

-- Re-open the *source* context before reducing an application. Free-variable
-- ids here are disjoint from the abstract interface and are removed again
-- before translation. All reduction is in the checked original environment.
private def locals (scope : Array Expr) : LocalContext × Array Expr := Id.run do
  let mut ctx : LocalContext := {}
  let mut xs := #[]
  for domain in scope, i in [:scope.size] do
    let v : FVarId := ⟨.num `local i⟩
    ctx := ctx.mkLocalDecl v v.name (domain.instantiateRev xs)
    xs := xs.push (mkFVar v)
  return (ctx, xs)

-- Look through only a bounded chain of head definitions to expose a
-- constructor. In particular, never normalize an arithmetic function just
-- to decide whether it computes. The native typecheck and subsequent
-- specialization are still required for every output of this adapter.
private def rawCtor? (env : Environment) (e : Expr) : Option (ConstructorVal × Array Expr) := do
  let mut x := e
  for _ in [:8] do
    x := x.consumeMData.headBeta
    let head := x.getAppFn
    let .const n _ := head | failure
    if let some (.ctorInfo c) := env.find? n then
      guard (!c.isUnsafe && x.getAppNumArgs == c.numParams + c.numFields)
      return (c, x.getAppArgs)
    let body ← delta? env head
    x := mkAppN body x.getAppArgs
  none

-- Recognize only the built-in instances, not arbitrary overloads. This
-- also avoids copying instance dictionaries into every lifted equality.
private def arithmeticOp? (x : Expr) (ints : Bool := false) : Option Expr := do
  guard (x.getAppNumArgs == 6)
  let .const name _ := x.getAppFn | none
  let inst := x.getAppPrefix 4 |>.appArg!
  for (op, cls, nat, nOp, int, iOp) in [(``HAdd.hAdd, ``instHAdd, ``instAddNat, ``Nat.add, ``Int.instAdd, ``Int.add),
      (``HMul.hMul, ``instHMul, ``instMulNat, ``Nat.mul, ``Int.instMul, ``Int.mul),
      (``HSub.hSub, ``instHSub, ``instSubNat, ``Nat.sub, ``Int.instSub, ``Int.sub)] do
    if op == name && inst.isAppOfArity cls 2 then
      let impl := inst.appArg!
      guard (impl.isConstOf nat || (ints && impl.isConstOf int))
      return mkApp2 (mkConst (if impl.isConstOf nat then nOp else iOp)) x.appFn!.appArg! x.appArg!
  none

private def intCast? (x : Expr) : Option Expr := do
  if x.isAppOfArity ``Nat.cast 3 && x.appFn!.appArg!.isConstOf ``instNatCastInt then
    return mkApp (mkConst ``Int.ofNat) x.appArg!
  if x.isAppOfArity ``OfNat.ofNat 3 && x.appArg!.isAppOfArity ``instOfNat 1 &&
      x.appArg!.appArg! == x.appFn!.appArg! then
    return mkApp (mkConst ``Int.ofNat) x.appFn!.appArg!
  none

-- Literal comparisons, constructor discriminators, and small bitwise
-- terms in decision proofs. Never run an arbitrary closed program here.
-- Bound both the syntax visited and all intermediates. These conversion
-- suggestions must still survive reapplication in the original kernel.
private def smallNat? (env : Environment) (e : Expr) (fuel : Nat := 10) : Option Nat := do
  let fuel+1 := fuel | none
  let x := e.consumeMData.headBeta
  if let .lit (.natVal k) := x then
    guard (k < 2^64)
    return k
  if x.isAppOfArity ``OfNat.ofNat 3 then
    let .lit (.natVal k) := x.appFn!.appArg! | none
    guard (k < 2^64 && x.appArg!.isAppOfArity ``instOfNatNat 1 && x.appArg!.appArg! == x.appFn!.appArg!)
    return k
  let .const name _ := x.getAppFn | none
  if x.isConstOf ``Nat.zero then return 0
  if x.isConst then
    let body ← delta? env x
    return ← smallNat? env body fuel
  if let .str family "ctorIdx" := name then
    guard x.isApp
    let mut spine := x.appArg!
    -- A mapped list has the same constructor index, not the same fields.
    for _ in [:4] do
      if family == ``List && spine.isAppOfArity ``List.map 4 then
        spine := spine.appArg!
      else break
    let (c, _) ← rawCtor? env spine
    guard (c.induct == family)
    return c.cidx
  if x.isAppOfArity ``Nat.succ 1 then
    let a ← smallNat? env x.appArg! fuel
    guard (a+1 < 2^64)
    return a+1
  -- Expose one closed unary Nat wrapper at a time (for example,
  -- a byte address computed from a slot). Do not evaluate arbitrary code.
  if x.getAppNumArgs == 1 && !x.hasLooseBVars then
    let .lam _ ty body _ ← delta? env x.getAppFn | none
    guard (ty.isConstOf ``Nat)
    return ← smallNat? env (body.instantiate1 x.appArg!) fuel
  if let some op := arithmeticOp? x then return ← smallNat? env op fuel
  guard (x.getAppNumArgs == 2 && [``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftRight, ``Nat.shiftLeft,
    ``Nat.add, ``Nat.sub, ``Nat.mul].contains name)
  let a ← smallNat? env x.appFn!.appArg! fuel
  let b ← smallNat? env x.appArg! fuel
  if name == ``Nat.land then return a &&& b
  if name == ``Nat.lor then return a ||| b
  if name == ``Nat.xor then return a ^^^ b
  if name == ``Nat.shiftRight then return a >>> min b 64
  if name == ``Nat.sub then return a - b
  let k := if name == ``Nat.add then a+b else if name == ``Nat.mul then a*b else a <<< min b 64
  guard (k < 2^64)
  return k

private def compareLit? (env : Environment) (e : Expr) : Option Expr := do
  let x := e.consumeMData.headBeta
  if x.isAppOfArity ``Bool.beq 2 then
    let (a, _) ← rawCtor? env x.appFn!.appArg!
    let (b, _) ← rawCtor? env x.appArg!
    guard (a.induct == ``Bool && b.induct == ``Bool)
    return mkConst (if a.cidx == b.cidx then ``Bool.true else ``Bool.false)
  guard (x.isAppOfArity ``Nat.beq 2 || x.isAppOfArity ``Nat.ble 2)
  let a ← smallNat? env x.appFn!.appArg!
  let b ← smallNat? env x.appArg!
  let result := if x.isAppOf ``Nat.beq then a == b else decide (a ≤ b)
  return mkConst (if result then ``Bool.true else ``Bool.false)

-- Apply a single primitive projection or recursor rule, keeping arguments
-- after the major premise (for example, a function-valued motive). The
-- caller controls how far to look for the scrutinee constructor.
private def reduceCase? (env : Environment) (e : Expr)
    (findCtor : Expr → Option (ConstructorVal × Array Expr)) : Option Expr := do
  let head := e.getAppFn
  if let .proj name idx obj := head then
    let (c, fields) ← findCtor obj
    guard (c.induct == name && idx < c.numFields)
    return mkAppN fields[c.numParams + idx]! e.getAppArgs
  let .const n ls := head | none
  let some (.recInfo r) := env.find? n | none
  guard (!r.isUnsafe && ls.length == r.levelParams.length && e.getAppNumArgs > r.getMajorIdx)
  let args := e.getAppArgs
  let (c, fields) ← findCtor args[r.getMajorIdx]!
  let rule ← r.rules.find? (·.ctor == c.name)
  guard (rule.nfields == c.numFields)
  let f := rule.rhs.instantiateLevelParams r.levelParams ls
  let x := mkAppN f (args.extract 0 (r.numParams + r.numMotives + r.numMinors))
  let y := mkAppN x (fields.extract c.numParams fields.size)
  return mkAppN y (args.extract (r.getMajorIdx+1) args.size)

-- Seek only a bounded constructor head, never a general WHNF. Split the
-- remaining allowance between the scrutinee and its branch. Only unfold
-- small natural literals into zero/succ for pattern matching.
private def expose? (env : Environment) (extraBeta : Nat) (e : Expr) (fuel : Nat) :
    Option (ConstructorVal × Array Expr) := do
  let fuel+1 := fuel | none
  let t := e.consumeMData.headBeta
  -- Iota can expose another lambda applied to a field. Charge each
  -- additional head reduction against the same constructor search.
  if extraBeta > 0 && t.isHeadBetaTarget then
    return ← expose? env (extraBeta-1) t fuel
  let head := t.getAppFn
  if let .letE _ _ v b _ := head then
    return ← expose? env extraBeta (mkAppN (b.instantiate1 v) t.getAppArgs) fuel
  if head.isLit || head.isConstOf ``OfNat.ofNat then
    let n ← smallNat? env t
    guard (n ≤ 64)
    let some (.ctorInfo c) := env.find? (if n == 0 then ``Nat.zero else ``Nat.succ) | none
    return (c, if n == 0 then #[] else #[mkRawNatLit (n-1)])
  if let .const name _ := head then
    if let some (.ctorInfo c) := env.find? name then
      guard (!c.isUnsafe && t.getAppNumArgs == c.numParams + c.numFields)
      return (c, t.getAppArgs)
    if let some b := compareLit? env t then return ← expose? env extraBeta b fuel
    if let some body := delta? env head then return ← expose? env extraBeta (mkAppN body t.getAppArgs) fuel
  -- A projection may need a record built by matching on an opaque pair.
  -- Product eta exposes the original minor with *both* fields supplied,
  -- without evaluating the pair. Spend one of the existing retry steps.
  if extraBeta > 0 && t.isAppOfArity ``Prod.rec 5 then
    let obj := t.appArg!
    let value := mkApp2 t.appFn!.appArg! (.proj ``Prod 0 obj) (.proj ``Prod 1 obj)
    return ← expose? env (extraBeta-1) value fuel
  let step ← reduceCase? env t fun s => expose? env extraBeta s (fuel/2)
  expose? env extraBeta step (fuel/2)

private def constructor? (env : Environment) (e : Expr) (extraBeta : Nat := 0) :
    Option (ConstructorVal × Array Expr) := do
  if let some c := rawCtor? env ((compareLit? env e).getD e) then return c
  -- Each nested case halves the remaining allowance; allow up to seven
  -- such splits through record and decision projections.
  expose? env extraBeta e 254

private def compute? (env : Environment) (e : Expr) (extraBeta : Nat) : Option Expr := do
  return (← reduceCase? env e (fun obj => constructor? env obj extraBeta)).headBeta

-- To express the branch types of a dependent elimination, specialize the
-- recursor to its parameters and motives only. Its cases and major premise
-- remain ordinary arguments supplied and checked by the translated term.
private def bindPrefix (scope : Array Expr) (e : Expr) : Expr × Array Expr := Id.run do
  let mut fn := e
  let mut args := #[]
  for j in [:scope.size] do
    if !fn.hasLooseBVars then break
    if fn.hasLooseBVar 0 then
      fn := mkLambda `x .default scope[scope.size-1-j]! fn
      args := args.push (mkBVar j)
    else fn := fn.lowerLooseBVars 1 1
  return (fn, args.reverse)

-- Peel one successor for indexing or offsets. Match the standard instance,
-- never a potentially overloaded HAdd.
private def predecessor? (env : Environment) (x : Expr) : Option Expr := do
  let x := x.consumeMData.headBeta
  if x.isAppOfArity ``Nat.succ 1 then return x.appArg!
  if x.isAppOfArity ``HAdd.hAdd 6 then
    let inst := x.getAppPrefix 4 |>.appArg!
    guard (inst.isAppOfArity ``instHAdd 2 && inst.appArg!.isConstOf ``instAddNat)
    guard ((smallNat? env x.appArg!) == some 1)
    return x.appFn!.appArg!
  if x.isAppOfArity ``Nat.add 2 && (smallNat? env x.appArg!) == some 1 then return x.appFn!.appArg!
  let n ← smallNat? env x
  guard (n != 0)
  return mkRawNatLit (n-1)

-- Cap the number of successors introduced for a single symbolic sum.
private def offsetLimit := 32

-- Keep the other coordinates generic for a fixed trailing offset (as in
-- add_assoc n m 1). On retry they may also have dependent, non-Nat types.
-- Never replace a whole lemma application by a proof of the target.
private def offsetLemma? (env : Environment) (type : Expr) (e : Expr) (align spines : Bool) :
    Option (Expr × Array Expr × Expr × Array Expr) := do
  let args := e.getAppArgs
  guard (args.size ≥ 2 && args.size ≤ 8)
  let mut t := type
  let mut xs := args.pop
  let mut domains := #[]
  for _ in [:xs.size] do
    guard (t.isForall && (align || t.bindingDomain!.isConstOf ``Nat))
    domains := domains.push t.bindingDomain!
    t := t.bindingBody!
  guard (t.isForall && t.bindingDomain!.isConstOf ``Nat)
  let vars := xs.mapIdx (fun i _ => mkBVar (xs.size-1-i))
  let mut body := mkAppN e.getAppFn vars
  if !e.appArg!.hasLooseBVars && (smallNat? env e.appArg!).any (· ≤ offsetLimit) then
    body := mkApp body e.appArg!
  else
    -- For a symbolic successor, specialize only its shape. For example,
    -- use (fun m i => f m (succ i)) on m and i, not the result of f.
    guard (spines && e.appArg!.hasLooseBVars)
    let p ← predecessor? env e.appArg!
    body := mkApp (body.liftLooseBVars 0 1) (mkApp (mkConst ``Nat.succ) (mkBVar 0))
    xs := xs.push p
    domains := domains.push (mkConst ``Nat)
  let f := domains.foldr (fun d b => mkLambda `arg .default d b) body
  let ty ← (Kernel.check env {} f).toOption
  return (f, #[], ty, xs)

-- Apart from theorems, only constructors of propositions with actual fields.
private def proofHead (env : Environment) (info : ConstantInfo) (align : Bool) : Bool := Id.run do
  if info.isTheorem then return true
  let .ctorInfo c := info | return false
  if !align || c.isUnsafe || c.numFields == 0 then return false
  let some (.inductInfo ind) := env.find? c.induct | return false
  let mut t := ind.type
  while t.isForall do t := t.bindingBody!
  return t.isProp

-- In a projection law such as nsm_get n cost resource, fixing n and cost
-- loses the constructor needed to compute the resource case. Instead keep
-- n as the argument. The caller has checked every earlier domain is data;
-- the final index must itself be a nullary constructor of a non-Prop type.
private def indexedLemma? (env : Environment) (type e : Expr) (args : Array Expr) :
    Option (Expr × Array Expr × Expr × Array Expr) := do
  guard (args.size ≥ 2 && args.size ≤ 8 && args[0]!.isBVar && type.isForall &&
    type.bindingDomain!.isConstOf ``Nat)
  let fixed := args.extract 1 args.size
  guard (fixed.all (!·.hasLooseBVars))
  let (ctor, _) ← rawCtor? env e.appArg!
  guard (ctor.numParams == 0 && ctor.numFields == 0)
  let some (.inductInfo ind) := env.find? ctor.induct | none
  let .sort u := ind.type | none
  guard u.isNeverZero
  let body := mkAppN (mkApp e.getAppFn (mkBVar 0)) fixed
  let fn := mkLambda `n .default (mkConst ``Nat) body
  let ty ← (Kernel.check env {} fn).toOption
  return (fn, #[], ty, #[args[0]!])

-- Some introductions interleave data (class instances, indices) with proof
-- premises. Lambda-lift across the proofs instead of specializing them.
-- At least one actual argument remains and every possible proof is kept.
private def specializeData? (env : Environment) (scope : Array Expr) (e : Expr) (s : Context) :
    Option (Expr × Array Expr × Expr × Array Expr) := do
  let align := s.align
  let .const name us := e.getAppFn | none
  let t ← env.find? name
  guard (proofHead env t align)
  let (outer, xs) := locals scope
  let mut ctx := outer
  let signature := t.instantiateTypeLevelParams us
  let mut type := signature
  let args := e.getAppArgs
  let mut fn := e.getAppFn
  let mut keep := #[]
  let mut ps := #[]
  let mut domains := #[]
  -- End of the last data block, and the number of premises it crosses.
  let mut block := (0, 0)
  let mut cut := block
  for i in [:args.size] do
    if i+1 == args.size && ps.isEmpty then break
    let .ok (.forallE _ a b _) := Kernel.whnf env ctx type | break
    let .ok sort := Kernel.check env ctx a | break
    let .ok (.sort u) := Kernel.whnf env ctx sort | break
    if u.isNeverZero then
      let data := args[i]!.instantiateRev xs
      type := b.instantiate1 data
      fn := mkApp fn data
      block := (i+1, ps.size)
      -- Ordinarily keep trailing data generic to avoid copying large terms.
      -- A stuck application can require its actual index after a premise.
      if align || ps.isEmpty || (!args[i]!.hasLooseBVars && (rawCtor? env args[i]!).isSome) then
        cut := block
    else
      cut := block
      let id : FVarId := ⟨.num `prem i⟩
      let p := mkFVar id
      ctx := ctx.mkLocalDecl id `h a
      domains := domains.push (a.abstract ps)
      ps := ps.push p
      keep := keep.push args[i]!
      type := b.instantiate1 p
      fn := mkApp fn p
  -- Fix only the last coordinate of a data telescope. If earlier
  -- arguments include proofs, align their domains with the actual data.
  if ps.isEmpty then
    if let some op := offsetLemma? env signature e align s.spines then return op
    if s.compact && cut.1 + 1 == args.size then
      if let some op := indexedLemma? env signature e args then return op
  let (n, count) := cut
  guard (n != 0)
  let rest := args.extract n args.size
  -- Leave proof premises following the last specialized argument as a
  -- direct application; this also keeps ordinary prefix packets stable.
  let mut spec := (fn.getAppPrefix n).abstract (ps.extract 0 count)
  for j in [:count] do
    spec := mkLambda `h .default domains[count-1-j]! spec
  let (arg, params) := bindPrefix scope (spec.abstract xs)
  let ty ← (Kernel.check env {} arg).toOption
  let actual := keep.extract 0 count ++ rest
  guard (!actual.isEmpty)
  return (arg, params, ty, actual)

-- Reify a primitive projection as a closed function of the record parameters
-- and the record. Its type is checked in the original environment. No Form
-- projection rule or untyped choice of a result type is required.
private def liftProjection (env : Environment) (scope : Array Expr) (name : Name)
    (idx : Nat) (x : Expr) : Except String (Expr × Array Expr) := do
  let (ctx, xs) := locals scope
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

-- Keep motives generic when the same definition is used both at concrete
-- arguments and in the type of a library lemma. Abstracting the two after
-- beta-reduction would give unrelated recursor parameters.
private def carriesMotive (e : Expr) : Bool := Id.run do
  let mut body := e
  while body.isLambda do body := body.bindingBody!
  let some m := body.getAppArgs[0]? | return false
  return m.isLambda && m.hasLooseBVars && m.bindingBody!.isForall && m.bindingBody!.hasLooseBVar 0

-- A hypothesis quantified over a record can be specialized to independent
-- fields without losing projection beta. Abstract a *general* elimination
-- lemma here, not the specialized hypothesis or any proof of the target.
-- Check its implementation and type in the original environment first.
private def recordElim? (env : Environment) (scope : Array Expr) (h x : Expr) :
    Option (Expr × Expr × Expr × String) := do
  guard h.isBVar
  let .const name us := x.getAppFn | none
  let some (.ctorInfo c) := env.find? name | none
  let some (.inductInfo info) := env.find? c.induct | none
  let n := c.numFields
  guard (!info.isUnsafe && !c.isUnsafe && info.ctors.length == 1 && info.numIndices == 0 &&
    c.numParams == 0 && n > 0 && n ≤ 16 && x.getAppNumArgs == n)
  let mut fields := #[]
  let mut pi := c.type.instantiateLevelParams c.levelParams us
  for _ in [:n] do
    guard (pi.isForall && !pi.bindingDomain!.hasLooseBVars)
    fields := fields.push pi.bindingDomain!
    pi := pi.bindingBody!
  let (ctx, xs) := locals scope
  let ty ← (Kernel.check env ctx (h.instantiateRev xs)).toOption
  let ty ← (Kernel.whnf env ctx ty).toOption
  guard ty.isForall
  guard (← (Kernel.isDefEq env ctx ty.bindingDomain! pi).toOption)
  let sort ← (Kernel.check env ctx ty).toOption
  guard (← (Kernel.isDefEq env ctx sort (mkSort Level.zero)).toOption)
  let vars := fields.mapIdx (fun i _ => mkBVar (n-1-i))
  let ps := fields.mapIdx (fun i _ => Expr.proj c.induct i (mkBVar 0))
  let pis := fun (body : Expr) => fields.foldr (fun d b => mkForall `x .default d b) body
  let lams := fun (body : Expr) => fields.foldr (fun d b => mkLambda `x .default d b) body
  let pTy := pis (mkSort Level.zero)
  let hTy := mkForall `w .default pi (mkAppN (mkBVar 1) ps)
  let ctor := mkAppN x.getAppFn vars
  let impl := mkLambda `p .default pTy (mkLambda `h .default hTy (lams (mkApp (mkBVar n) ctor)))
  let type := mkForall `p .default pTy (mkForall `h .default hTy (pis (mkAppN (mkBVar (n+1)) vars)))
  let actual ← (Kernel.check env {} impl).toOption
  guard (← (Kernel.isDefEq env {} actual type).toOption)
  let body := (ty.abstract xs).bindingBody!.liftLooseBVars 1 n
  return (impl, type, lams (body.instantiate1 ctor), token c.induct.toString)

private def smallInt? (env : Environment) (e : Expr) : Option Int := do
  let mut x := e.consumeMData
  let neg := x.isAppOfArity ``Neg.neg 3 && x.appFn!.appArg!.isConstOf ``Int.instNegInt
  if neg then x := x.appArg!.consumeMData
  let n ← if x.isAppOfArity ``Int.ofNat 1 then smallNat? env x.appArg! else do
    guard (x.isAppOfArity ``OfNat.ofNat 3 && x.appArg!.isAppOfArity ``instOfNat 1 &&
      x.appArg!.appArg! == x.appFn!.appArg!)
    smallNat? env x.appFn!.appArg!
  return if neg then -Int.ofNat n else Int.ofNat n

-- Reduce only a decision whose particular decider and operands are known,
-- never an arbitrary closed expression, even if it has a tiny syntax tree.
private def literalDecision? (env : Environment) (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Decidable.decide 2)
  let d := e.appArg!.consumeMData
  let .const name _ := d.getAppFn | none
  guard (d.getAppNumArgs == 2)
  let convert ← if [``Nat.decLe, ``Nat.decLt, ``Nat.decEq].contains name then
      some (fun x => (smallNat? env x).map Int.ofNat)
    else if [``Int.decLe, ``Int.decLt, ``Int.decEq].contains name then some (smallInt? env) else none
  let a ← convert d.appFn!.appArg!
  let b ← convert d.appArg!
  let ok := if name == ``Nat.decLe || name == ``Int.decLe then decide (a ≤ b)
            else if name == ``Nat.decLt || name == ``Int.decLt then decide (a < b) else a == b
  return mkConst (if ok then ``Bool.true else ``Bool.false)

-- When an application cannot compute, retain its generic typed head. In
-- particular, never expand a symbolic bit operation into its full recursor.
private def keepData (name : Name) : Bool :=
  [``List.append, ``List.length, ``List.drop, ``GetElem?.getElem?, ``List.instGetElem?NatLtLength,
    ``Nat.beq, ``Nat.ble, ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight,
    ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow].contains name

-- One definitional step on a known spine. Keep the generic operation
-- opaque rather than copying course-of-values recursion and proof fields.
private def listStep? (env : Environment) (e : Expr) : Option Expr := do
  let head := e.getAppFn
  if e.isAppOfArity ``List.append 3 then
    let (c, fields) ← constructor? env e.appFn!.appArg!
    if c.name == ``List.nil then return e.appArg!
    guard (c.name == ``List.cons)
    let step := mkApp2 e.appFn!.appFn! fields[2]! e.appArg!
    return mkApp3 (mkConst ``List.cons head.constLevels!) fields[0]! fields[1]! step
  if e.isAppOfArity ``List.length 2 then
    let (c, fields) ← constructor? env e.appArg!
    if c.name == ``List.nil then return mkRawNatLit 0
    guard (c.name == ``List.cons)
    return mkApp (mkConst ``Nat.succ) (mkApp e.appFn! fields[2]!)
  if e.isAppOfArity ``List.drop 3 then
    let n := e.appFn!.appArg!
    if smallNat? env n == some 0 then return e.appArg!
    let (c, fields) ← constructor? env e.appArg!
    let j ← predecessor? env n
    if c.name == ``List.nil then return e.appArg!
    guard (c.name == ``List.cons)
    return mkApp2 e.appFn!.appFn! j fields[2]!
  guard (e.isAppOfArity ``GetElem?.getElem? 7)
  let pre := e.appFn!.appFn!
  guard (pre.appArg!.isAppOfArity ``List.instGetElem?NatLtLength 1)
  let ty := pre.appArg!.appArg!
  let ls := pre.appArg!.getAppFn.constLevels!
  let (c, fields) ← constructor? env e.appFn!.appArg!
  if c.name == ``List.nil then return mkApp (mkConst ``Option.none ls) ty
  guard (c.name == ``List.cons)
  if smallNat? env e.appArg! == some 0 then return mkApp2 (mkConst ``Option.some ls) ty fields[1]!
  return mkApp2 pre fields[2]! (← predecessor? env e.appArg!)

-- When even the aligned argument types disagree, a symbolic offset can
-- block conversion: m + succ i must have the same shape as succ (m + i).
-- Peel just one constructor at a time. Keep the variable as a parameter.
private def offsetStep? (env : Environment) (e : Expr) (spines : Bool) : Option Expr := do
  guard (e.isAppOfArity ``Nat.add 2)
  let y := e.appArg!
  if let some k := smallNat? env y then
    guard (k ≤ offsetLimit)
    let mut t := e.appFn!.appArg!
    for _ in [:k] do t := mkApp (mkConst ``Nat.succ) t
    return t
  guard spines
  if y.isAppOfArity ``List.length 2 then
    return mkApp e.appFn! (← listStep? env y)
  return mkApp (mkConst ``Nat.succ) (mkApp e.appFn! (← predecessor? env y))

-- The dependent branches of dite need a shared motive for symbolic
-- conditions. Only specialize it when the actual decider exposes a Boolean.
private def knownDecision (env : Environment) (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``dite 5 do return false
  let args := e.getAppArgs
  let test := mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!
  return (constructor? env test).isSome

-- An inner append can expose a constructor only after its class projections
-- have reduced. Abstracting the outer operation first loses that conversion.
-- Take one step, only using definitions already selected by the search.
private def operandStep? (env : Environment) (unfolds : Choices) (extraBeta : Nat)
    (e : Expr) : Option Expr := do
  let x := e.consumeMData
  if x.isHeadBetaTarget then return x.headBeta
  if let some y := compute? env x extraBeta then return y
  let f := x.getAppFn
  guard (f.isConst && unfolds.contains f)
  if keepData f.constName! then return ← listStep? env x
  let d ← delta? env f
  guard (!carriesMotive d || knownDecision env x)
  return (mkAppN d x.getAppArgs).headBeta

-- Do not inline proof bindings. A let-bound record, however, can hide the
-- constructor from a field projection until after it has been abstracted.
private def recordValue (env : Environment) (v : Expr) : Bool := Id.run do
  let .const n _ := v.getAppFn | return false
  let some (.ctorInfo c) := env.find? n | return false
  let some (.inductInfo ind) := env.find? c.induct | return false
  let mut ty := ind.type
  while ty.isForall do ty := ty.bindingBody!
  let .sort u := ty | return false
  return u.isNeverZero && !c.isUnsafe && ind.ctors.length == 1 && ind.numIndices == 0 &&
    c.numFields != 0 && v.getAppNumArgs == c.numParams + c.numFields

-- For h (make x y), a dependent result may project a field of make x y.
-- Lift (fun x y h => h (make x y)), not the proof h or its conclusion.
-- Require a single delta step to a concrete record and only local inputs.
private def recordIndex? (env : Environment) (scope : Array Expr) (e : Expr) :
    Option (Expr × Array Expr × Expr × String) := do
  let .app (.const n us) x := e | none
  guard (x.isApp && x.getAppArgs.all (·.isBVar))
  let some (.thmInfo info) := env.find? n | none
  let d ← delta? env x.getAppFn
  guard (recordValue env (mkAppN d x.getAppArgs).headBeta)
  let t := info.type.instantiateLevelParams info.levelParams us
  guard (t.isForall && t.bindingBody!.hasLooseBVar 0)
  let body := mkApp (mkBVar 0) (x.liftLooseBVars 0 1)
  let (fn, args) := bindPrefix scope (mkLambda `h .default t body)
  let type ← (Kernel.check env {} fn).toOption
  return (fn, args, type, token x.getAppFn.constName!.toString)

-- Lean's literal matcher uses a dependent if and transports the selected
-- branch back to the scrutinee. After reducing that if, its evidence is
-- reflects_decide, not syntactically rfl. For the standard Nat decider on
-- equal literals the source Eq.rec K rule returns the *original minor*.
-- Do not replace an equality proof or assume an arbitrary test succeeded.
private def literalBranch? (env : Environment) (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Eq.ndrec_symm 6)
  let args := e.getAppArgs
  let evidence := args[5]!
  guard (args[0]!.isConstOf ``Nat && evidence.isAppOfArity ``Decidable.reflects_decide 2)
  let dec := evidence.appArg!
  guard (dec.isAppOfArity ``instDecidableEqNat 2 && dec.appFn!.appArg! == args[4]! &&
    dec.appArg! == args[1]! && !dec.hasLooseBVars)
  let k ← smallNat? env args[1]!
  guard (smallNat? env args[4]! == some k)
  return args[3]!

-- Type spelling of an actual argument, before generalization. Look through
-- only bounded head steps (including id wrappers and Not). This proposes a
-- domain, never proves a conversion or replaces the actual argument.
private def stripId (e : Expr) : Expr := Id.run do
  let mut x := e.consumeMData
  for _ in [:4] do
    if x.isAppOfArity ``id 2 then x := x.appArg!.consumeMData else break
  return x

private def functionType? (env : Environment) (type : Expr) : Option Expr := do
  let mut t := type.consumeMData
  for _ in [:5] do
    if t.isForall then return t
    let f ← delta? env t.getAppFn
    t := (mkAppN f t.getAppArgs).headBeta
  none

private def stated? (env : Environment) (scope : Array Expr) (x : Expr)
    (fuel : Nat := 5) : Option Expr := do
  let fuel + 1 := fuel | none
  let x := stripId x
  if let .lam n a b bi := x then
    let body ← stated? env (scope.push a) b fuel
    return mkForall n bi a body
  let mut ty ← match x.getAppFn with
    | .bvar i => do
      guard (i < scope.size)
      pure (scope[scope.size-1-i]!.liftLooseBVars 0 (i+1))
    | .const n us => do
      let some info := env.find? n | none
      guard (!info.isUnsafe)
      pure (info.instantiateTypeLevelParams us)
    | _ => none
  for a in x.getAppArgs do
    let pi ← functionType? env ty
    ty := pi.bindingBody!.instantiate1 a
  return ty

-- In h (read owner next), the result type of h can compute on `read`.
-- Once h is an opaque variable, unfolding the result at its other uses
-- cannot recover this conversion. Lift (fun h owner next => h (read owner
-- next)), *not* the particular h or its result. The supplied function,
-- including any proof arguments, and the constructor fields stay explicit.
private def indexApp? (env : Environment) (scope : Array Expr) (e : Expr) :
    Option (Expr × Array Expr × Expr × Array Expr × String) := do
  let .app h arg := e | none
  guard (h.isBVar || h.getAppFn.constName?.any (fun n => (env.find? n).any (·.isTheorem)))
  let ty ← stated? env scope h
  let pi ← functionType? env ty
  guard (pi.bindingBody!.hasLooseBVar 0)
  let (body, actual, name) ← if pi.bindingDomain!.isConstOf ``Nat then do
    if arg.hasLooseBVars then
      guard h.isBVar
      let p ← predecessor? env arg
      let x := mkApp (mkConst ``Nat.succ) (mkBVar 0)
      pure (mkLambda `i .default (mkConst ``Nat) (mkApp (mkBVar 1) x), #[p], "succ")
    else
      guard (h.getAppArgs.all (fun a => !a.hasLooseBVars && (smallNat? env a).isSome))
      let k ← smallNat? env arg
      guard (k ≤ offsetLimit)
      guard (← (Kernel.isDefEq env {} arg (mkRawNatLit k)).toOption)
      pure (mkApp (mkBVar 0) (mkRawNatLit k), #[], s!"nat:{k}")
  else do
    let .const n _ := arg.getAppFn | none
    let some (.ctorInfo c) := env.find? n | none
    let some (.inductInfo ind) := env.find? c.induct | none
    guard ((h.isBVar && c.numParams == 0) || c.induct == ``List || c.induct == ``Option)
    let mut t := ind.type
    while t.isForall do t := t.bindingBody!
    let .sort u := t | none
    guard (u.isNeverZero && !c.isUnsafe && c.numFields ≤ 4 && arg.getAppNumArgs == c.numParams + c.numFields)
    let ctor := arg.getAppPrefix c.numParams
    -- For a singleton, specialize both cons and the empty spine, not its element.
    let singleton := n == ``List.cons && arg.appArg!.isAppOfArity ``List.nil 1 &&
      arg.appArg!.appArg! == ctor.appArg!
    let count := if singleton then c.numFields-1 else c.numFields
    let fields := arg.getAppArgs.extract c.numParams (c.numParams + count)
    -- Make room for h outside the field binders. Only independent fields.
    let mut ct := (← stated? env scope ctor).liftLooseBVars 0 1
    let mut ds := #[]
    for _ in [:count] do
      guard (ct.isForall && !ct.bindingBody!.hasLooseBVar 0)
      ds := ds.push ct.bindingDomain!
      ct := ct.bindingBody!
    let mut x := ctor.liftLooseBVars 0 (count+1)
    for i in [:count] do x := mkApp x (mkBVar (count-1-i))
    if singleton then x := mkApp x (arg.appArg!.liftLooseBVars 0 (count+1))
    let body := ds.foldr (fun d b => mkLambda `x .default d b) (mkApp (mkBVar count) x)
    pure (body, fields, token n.toString)
  let (fn, params) := bindPrefix scope (mkLambda `h .default ty body)
  let type ← (Kernel.check env {} fn).toOption
  return (fn, params, type, actual, name)

-- Kernel queries charge a thread-local counter in the pinned Lean build.
-- Meter each submission independently of earlier searches in the batch.
-- Wait immediately and discard the environment: no concurrent mutation.
private def checkAlone (env : Environment) (decl : Declaration) (fuel depth : USize) :
    Except String Unit :=
  (Task.spawn (prio := .dedicated) fun _ =>
    (checked (env.addDeclCore fuel depth decl none (doCheck := true))).map (fun _ => ())).get

-- For example, an Omega lemma may expect a computed inequality while the
-- supplied proof uses its reduced form. Abstracting all the computations
-- separately would lose that conversion. Try the stated domains instead,
-- keeping the same function, binder order, premises and result. Only locals
-- already captured by bindPrefix may occur in the replacement domains.
private def alignPremises (env : Environment) (scope : Array Expr) (fn type : Expr)
    (params actual : Array Expr) (minors : Bool := false) : StateT Context (Except String) Expr := do
  if actual.isEmpty || !(← get).align then return type
  let args := params ++ actual
  let mut ds := #[]
  let mut t := type
  let mut changed := false
  let xs := scope.mapIdx fun i _ => mkFVar ⟨.num `local i⟩
  let ys := params.map (·.instantiateRev xs)
  for arg in args, i in [:args.size] do
    let some pi := functionType? env t | break
    let mut d := pi.bindingDomain!
    -- First avoid copying induction steps into the eliminator interface.
    -- On a later retry use the branch's *type*, still checking the entire
    -- recursor prefix against the proposal and supplying the actual lambda.
    if i ≥ params.size && ((← get).branches || !(minors && arg.consumeMData.isLambda)) then
      if let some ty := stated? env scope arg then
        let lifted := ((ty.instantiateRev xs).abstract ys).liftLooseBVars 0 (i - params.size)
        if !lifted.hasFVar && lifted != d then
          d := lifted
          changed := true
    ds := ds.push d
    t := pi.bindingBody!
  if !changed then return type
  let newType := ds.foldr (fun d body => mkForall `x .default d body) t
  let cache := (← get).proposals
  let key := (fn, newType)
  if let some ok := cache[key]? then return if ok then newType else type
  if cache.size ≥ 128 then return type
  -- Submit the unchanged function against the *entire* proposed type in the
  -- source kernel. Discard the environment; failure only drops a suggestion.
  let decl := Declaration.defnDecl {
    name := .num `premiseCheck 0, type := newType, value := fn,
    levelParams := universeNames, hints := .abbrev, safety := .safe }
  let ok := (checkAlone env decl 400000 4096).isOk
  modify fun s => {s with proposals := cache.insert key ok}
  return if ok then newType else type

-- Keep constants opaque unless conversion actually needs a definition. The
-- translation is expressed as open syntax with one fresh variable per slot;
-- only the emitter below assigns PF1 tokens to these variables.
private partial def translate (env : Environment) (root : Name) (unfolds : Choices)
    (scope : Array Expr) (binder : Nat) (e : Expr) : StateT Context (Except String) Expr := do
  let n := (← get).remaining
  if n == 0 then throw "expression budget"
  modify fun s => {s with remaining := n-1}
  let charge := fun (cost : Nat) => do
    if (← get).expanded + cost > 131072 then throw "expression budget"
    modify fun s => {s with expanded := s.expanded + cost, weight := s.weight + cost}
  charge 1
  let cached := fun (ctx : Array Expr) (id : Nat) (x : Expr) => do
    if !(← get).align || !x.isApp || (x.hasLooseBVars && !(← get).compact) || x.getAppNumArgs < 2 then
      return ← translate env root unfolds ctx id x
    let key := (if x.hasLooseBVars then id else 0, x)
    if let some (value, cost) := (← get).applications[key]? then
      charge cost
      return value
    let before := (← get).weight
    let value ← translate env root unfolds ctx id x
    modify fun s => {s with applications := s.applications.insert key (value, s.weight - before)}
    return value
  -- Each binder consumes a distinct nonzero visit ticket n. Reuse open
  -- syntax only inside that binder, never in a sibling at the same depth.
  let visit := fun (ctx : Array Expr) => cached ctx (if ctx.isEmpty then 0 else binder)
  let under := fun (a : Expr) => cached (scope.push a) n
  let param := fun (arg : Expr) (type : Expr) (description : String) => do
    if let some i := (← get).ids[(arg, type)]? then return mkFVar (varId i)
    -- A new domain is emitted only once, not on each use of the
    -- application that introduced it. Keep its charge in expanded.
    let before := (← get).weight
    let domain ← visit #[] type
    modify fun s => {s with weight := before}
    let i := (← get).args.size
    if i ≥ 1024 then throw "too many external dependencies"
    modify fun s => {s with ids := s.ids.insert (arg, type) i, args := s.args.push ⟨arg, domain, description⟩}
    return mkFVar (varId i)
  let head := e.getAppFn
  if head.isConstOf root then throw "circular reference"
  -- The base case of Nat.rec may use either spelling of zero.
  if (← get).align then
    if e.isConstOf ``Nat.zero then return ← visit #[] (mkRawNatLit 0)
    if e.isAppOfArity ``OfNat.ofNat 3 then
      if let some k := smallNat? env e then return ← visit #[] (mkRawNatLit k)
    if let some op := arithmeticOp? e (← get).compact then return ← visit scope op
    if (← get).compact then
      if let some x := intCast? e then return ← visit scope x
      -- Omega repeats long lists of casts. Lift just the typed constructor
      -- prefix; both the natural and the tail remain ordinary arguments.
      if e.isAppOfArity ``List.cons 2 && e.appFn!.appArg!.isConstOf ``Int then
        let x := (intCast? e.appArg!).getD e.appArg!
        if x.isAppOfArity ``Int.ofNat 1 then
          let body := mkApp e.appFn! (mkApp (mkConst ``Int.ofNat) (mkBVar 0))
          let fn := mkLambda `n .default (mkConst ``Nat) body
          let ty ← ofExcept (checked (Kernel.check env {} fn))
          let f ← param fn ty "List.cons:Int.ofNat"
          return mkApp f (← visit scope x.appArg!)
    if (← get).indices then
      if let some (fn, params, type, actual, name) := indexApp? env scope e then
        let f ← param fn type s!"index:{name}"
        let applied := mkApp (mkAppN f params) (← visit scope e.appFn!)
        return mkAppN applied (← actual.mapM (visit scope))
    if (← get).branches then
      if let some x := literalBranch? env e then return ← visit scope x
      -- The zero equation needs neither recursion nor exponentiation.
      if e.isAppOfArity ``Nat.pow 2 && smallNat? env e.appArg! == some 0 then
        return ← visit #[] (mkRawNatLit 1)
    if (← get).spines then
      if let some x := offsetStep? env e true then return ← visit scope x
  if let some b := compareLit? env e then return ← visit #[] b
  if e.isApp && head.isConst && unfolds.contains head then
    if keepData head.constName! then
      if let some x := listStep? env e then return ← visit scope x
      if let some k := smallNat? env e then return ← visit #[] (mkRawNatLit k)
      if !(← get).spines then
        if let some x := offsetStep? env e false then return ← visit scope x
      if (← get).operands && e.isAppOfArity ``List.append 3 then
        -- Charge a fresh visit to the entire application for each step.
        if let some x := operandStep? env unfolds (← get).extraBeta e.appFn!.appArg! then
          return ← visit scope (mkApp2 e.appFn!.appFn! x e.appArg!)
    else
      if let some d := delta? env head then
        if let some x := literalDecision? env e then return ← visit #[] x
        if carriesMotive d && !knownDecision env e then
          -- On retry, a sparse matcher may already have a constructor
          -- scrutinee. Reduce that single redex before copying every
          -- dependent branch into a generic eliminator parameter.
          if (← get).align then
            let call := (mkAppN d e.getAppArgs).headBeta
            if let some x := compute? env call (← get).extraBeta then
              return ← visit scope x
            -- A splitter can quantify over evidence for the selected arm.
            -- When its scrutinee is symbolic, keep this actual motive in
            -- the eliminator's prefix so each minor sees its constructor.
            -- Non-quantified motives must still share the generic function.
            if (← get).operands && e.getAppArgs[0]?.any (fun m => m.isLambda && m.bindingBody!.isForall) then
              if let .const n _ := call.getAppFn then
                if let some (.recInfo r) := env.find? n then
                  if call.getAppNumArgs > r.getMajorIdx then return ← visit scope call
          return mkAppN (← visit #[] d) (← e.getAppArgs.mapM (visit scope))
        return ← visit scope (mkAppN d e.getAppArgs).headBeta
      if (← get).align then
        if let some (fn, args, type, name) := recordIndex? env scope e then
          let f ← param fn type s!"index:{name}"
          return mkApp (mkAppN f args) (← visit scope e.appFn!)
      if let some (fn, args, type, rest) := specializeData? env scope e (← get) then
        let type ← alignPremises env scope fn type args rest
        let f ← param fn type s!"lemma:{token head.constName!.toString}"
        return mkAppN (mkAppN f args) (← rest.mapM (visit scope))
  if let some x := compute? env e (← get).extraBeta then return ← visit scope x
  if e.isHeadBetaTarget then return ← visit scope e.headBeta
  if let .const n _ := head then
    if let some (.recInfo r) := env.find? n then
      let cut := r.numParams + r.numMotives
      let arity := e.getAppNumArgs
      if (arity == cut || ((← get).align && arity == cut + r.numMinors)) &&
          -- A constant motive needs no iota reduction in the branch types.
          -- Preserve common eliminators across their different use sites.
          (e.getAppArgs.extract r.numParams cut).any (fun m =>
            r.numIndices != 0 || !m.isLambda || m.bindingBody!.headBeta.hasLooseBVar 0) then
        -- Only the prefix is lifted. Even with aligned minor types the
        -- branches and major premise are still supplied as ordinary terms.
        let (fn, args) := bindPrefix scope (e.getAppPrefix cut)
        let type ← ofExcept (checked (Kernel.check env {} fn))
        let rest := e.getAppArgs.extract cut arity
        let type ← alignPremises env scope fn type args rest (minors := true)
        let f ← param fn type s!"rec:{token n.toString}"
        return mkAppN (mkAppN f args) (← rest.mapM (visit scope))
  match e with
  | .mdata _ t => visit scope t
  | .letE _ a v b true =>
    if (← get).operands && b.hasLooseBVar 0 && recordValue env v then
      return ← visit scope (b.instantiate1 v)
    let fn := mkLambda `x .default (← visit scope a) (← under a b)
    return mkApp fn (← visit scope v)
  | .letE _ _ v b false => visit scope (b.instantiate1 v)
  | .sort u => return mkSort u.normalize
  | .bvar _ => return e
  | .app f x =>
    if let some (impl, type, motive, name) := recordElim? env scope f x.consumeMData then
      let elim ← param impl type s!"record:{name}"
      let m ← visit scope motive
      return mkAppN (mkApp2 elim m f) (← x.consumeMData.getAppArgs.mapM (visit scope))
    return mkApp (← visit scope f) (← visit scope x)
  | .lam _ a b _ => return mkLambda `x .default (← visit scope a) (← under a b)
  | .forallE _ a b _ => return mkForall `x .default (← visit scope a) (← under a b)
  | .mvar .. | .fvar .. => throw "open expression"
  | .proj name idx x =>
    let (fn, params) ← ofExcept (liftProjection env scope name idx x)
    let type ← ofExcept (checked (Kernel.check env {} fn))
    let f ← param fn type s!"proj:{token name.toString}:{idx}"
    return mkApp (mkAppN f (← params.mapM (visit scope))) (← visit scope x)
  | .const name ls =>
    if unfolds.contains e && !keepData name then
      if let some d := delta? env e then return ← visit #[] d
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
  if !x.hasLooseBVars && !y.hasLooseBVars then
    if let .ok true := Kernel.isDefEq env ctx x y then return []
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
    let id : FVarId := ⟨.num `cut ctx.numIndices⟩
    let ctx := ctx.mkLocalDecl id `cut x.bindingDomain!
    let inst := fun (s : Expr) => s.bindingBody!.instantiate1 (mkFVar id)
    return heads env ctx args (inst x) (inst y) (fuel-1)
  return [x, y].filterMap candidate

-- Kernel exceptions carry private local names. A nested check creates its
-- own local names starting at zero. Reopen non-interface binders under
-- disjoint ids so an outer local cannot capture a new binder during diagnosis.
private def reopen (ctx : LocalContext) (e : Expr) : LocalContext × Expr := Id.run do
  let mut out : LocalContext := {}
  let mut old := #[]
  let mut fresh := #[]
  for d in ctx do
    let id : FVarId := match d.fvarId.name with
      | .num `arg _ => d.fvarId
      | _ => ⟨.num `bound out.numIndices⟩
    let ty := d.type.replaceFVars old fresh
    if let some v := d.value? then
      out := out.mkLetDecl id d.userName ty (v.replaceFVars old fresh)
    else
      out := out.mkLocalDecl id d.userName ty d.binderInfo
    if id != d.fvarId then
      old := old.push (mkFVar d.fvarId)
      fresh := fresh.push (mkFVar id)
  return (out, e.replaceFVars old fresh)

-- None: no mismatch. Some []: mismatch with no further definition to try.
private def needed (env : Environment) (r : Root) (unfolds : Choices) (align : Bool) :
    Option (List Expr) := Id.run do
  let rec inspect (fuel : Nat) (ex : Kernel.Exception) : List Expr := match ex with
    | .appTypeMismatch _ ctx app fn arg =>
      -- If following the definition heads failed, first try the signature
      -- of the outer lemma or its argument. Unfold id to expose a premise.
      let uses := [app, app.appArg!].filterMap fun use => do
        let mut call := use
        if align then
          for _ in [:4] do
            if call.isLambda then call := call.bindingBody! else break
        let .fvar ⟨.num `arg i⟩ := call.getAppFn | none
        let d ← r.args[i]?
        let .const n _ := d.arg | none
        guard (!unfolds.contains d.arg)
        let info ← env.find? n
        if proofHead env info align then return (d.arg, true)
        let .defnInfo v := info | none
        guard (v.safety == .safe)
        return (d.arg, n == ``id)
      let early := uses.filterMap fun (d, p) => if p then some d else none
      if align && !early.isEmpty then early else
        let ty := (Kernel.whnf env ctx fn).toOption.getD fn
        let ds := if ty.isForall then heads env ctx r.args ty.bindingDomain! arg else []
        if ds.any (!unfolds.contains ·) then ds else uses.map Prod.fst
    | .funExpected _ ctx (.app f _) =>
      let (ctx, f) := reopen ctx f
      match Kernel.check env ctx f with
      | .ok ty => heads env ctx r.args ty (mkSort 0)
      | .error inner => match fuel with
        | 0 => []
        | n+1 => inspect n inner
    | .typeExpected _ ctx t =>
      let (ctx, t) := reopen ctx t
      let ty := (Kernel.check env ctx t).toOption.getD t
      heads env ctx r.args ty (mkSort 0)
    | _ => []
  let mut ctx : LocalContext := {}
  for d in r.args, i in [:r.args.size] do
    if let .error ex := Kernel.check env ctx d.domain then return some (inspect 16 ex)
    ctx := ctx.mkLocalDecl (varId i) `d d.domain
  if let .error ex := Kernel.check env ctx r.goal then return some (inspect 16 ex)
  match Kernel.check env ctx r.proof with
  | .error ex => return some (inspect 16 ex)
  | .ok ty =>
    if let .ok true := Kernel.isDefEq env ctx ty r.goal then return none
    return some (heads env ctx r.args ty r.goal)

private partial def packet (e : Expr) : Except String String := do
  match e with
  | .sort l => return (if l.hasParam then "u " else "s ") ++ (← level l)
  | .bvar i => return s!"b {i}"
  | .fvar ⟨.num `arg i⟩ => return s!"c {i}"
  | .app f x => return s!"a {← packet f} {← packet x}"
  | .lam _ a b _ => return s!"f {← packet a} {← packet b}"
  | .forallE _ a b _ => return s!"p {← packet a} {← packet b}"
  | _ => throw "unexpected PF1 expression"

-- The first pass preserves compact, already accepted interfaces. Only a
-- failed conversion search justifies restarting with premise alignment.
private def search (env : Environment) (t : TheoremVal) (align : Bool) :
    Except String (Root × Bool) := do
  let mut unfolds : Choices := {}
  let mut extraBeta := 0
  let mut spines := false
  let mut branches := false
  let mut indices := false
  let mut operands := false
  let mut compact := false
  let mut proposals : Proposals := {}
  let attempts := 40
  for i in [:attempts] do
    let attempt : Except String (Expr × Expr × Context) := do
      let (goal, st) ← translate env t.name unfolds #[] 0 t.type
        { extraBeta, proposals, align, spines, compact, branches, indices, operands }
      let (proof, st) ← translate env t.name unfolds #[] 0 t.value st
      return (goal, proof, st)
    -- Existing aligned interfaces can already fit after the unaligned pass
    -- runs out. Change data representation only if alignment itself fails.
    -- Recompute unfolding choices, not the attempt or proposal allowance.
    if let .error "expression budget" := attempt then
      if align && !compact && i+1 < attempts then
        compact := true
        unfolds := {}
        extraBeta := 0
        spines := false
        continue
    let (goal, proof, st) ← attempt
    proposals := st.proposals
    let r : Root := ⟨t, st.args, goal, proof, ""⟩
    if let some ds := needed env r unfolds align then
      if ds.any (!unfolds.contains ·) then
        -- A projection can compute to a sum. Try that definition before
        -- expanding every small offset on the other side of the mismatch.
        let first := if compact then ds.filter (!·.isConstOf ``Nat.add) else ds
        let next := if first.any (!unfolds.contains ·) then first else ds
        for d in next do unfolds := unfolds.insert d
        continue
      -- A stuck elimination can need more than one head beta step. Only
      -- look further on a mismatch, not in an already valid telescope:
      -- eager reduction can expand a compact recursive proof enormously.
      -- This spends one of this pass’s 40 attempts and keeps prior choices.
      if extraBeta == 0 then
        extraBeta := 3
        continue
      -- Try matching symbolic offsets only after the cheaper attempts,
      -- still within the same bounded loop.
      if align && !spines then
        spines := true
        continue
      if align && !branches && i+1 < attempts then
        branches := true
        continue
      if align && !indices && i+1 < attempts then
        indices := true
        continue
      if align && !operands && i+1 < attempts then
        operands := true
        continue
      return (r, false)
    return (r, true)
  throw "conversion budget"

private def encode (env : Environment) (t : TheoremVal) (i : Nat) : Except String Root := do
  -- Alpha-rename, without grounding, all parameters of the original theorem.
  unless t.levelParams.length ≤ universeNames.length do throw "too many universes"
  let names := universeNames.take t.levelParams.length
  let subst := fun (e : Expr) => e.instantiateLevelParams t.levelParams (names.map Level.param)
  let t := {t with type := subst t.type, value := subst t.value, levelParams := names}
  let r ← match search env t false with
    | .ok (r, true) => pure r
    | .ok (_, false) | .error "conversion budget" | .error "expression budget" =>
      (search env t true).map Prod.fst
    | .error err => throw err
  -- Extraction is structural. Even if the search got stuck, acceptance
  -- still requires a native verdict, exact replay and specialization.
  let last := String.ofList (t.name.toString.toList.reverse.takeWhile
    (fun c => c.toNat < 128 && c.isAlphanum)).reverse
  let ident := s!"T{i}_" ++ (last.take 32).toString
  let mut text := s!"theorem {ident} {token t.name.toString} {r.args.size}\n"
  for dep in r.args do text := text ++ s!"dep {dep.description} {← packet dep.domain}\n"
  return { r with text := text ++ s!"target {← packet r.goal}\nproof {← packet r.proof}\nend\n" }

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
  -- Ask the kernel to add a fresh theorem of the exact source type. Unlike
  -- a raw isDefEq call this also bounds work unfolding source definitions.
  -- Each submission is independent: discard the resulting environment.
  let result := Declaration.thmDecl {
    name := .num r.decl.name 0, levelParams := r.decl.levelParams,
    type := r.decl.type, value := applied }
  checkAlone env result 2000000 8192

private def extract (env : Environment) (mod : Name) : IO (Array Root × String) := do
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
        if wire.utf8ByteSize > 8388608 then throw (IO.userError "module too large")
      | .error e => throw (IO.userError s!"{n}: {e}")
  if roots.isEmpty then throw (IO.userError "no theorems")
  return (roots, wire)

-- Each segment starts with a fresh, empty environment. No proper prefix,
-- duplicate, reordered or unverified tail can complete a module.
private def matchFrames (env empty : Environment) (roots : Array Root)
    (paths : Array System.FilePath) : IO Nat := do
  let mut next := 0
  let mut deps := 0
  for path in paths do
    match replay empty (← IO.FS.readBinFile path) with
    | .error (i, msg) => throw (IO.userError s!"reject {i} {msg}")
    | .ok (count, proofs, native) =>
      unless count > 0 && proofs == count && next + count ≤ roots.size do
        throw (IO.userError "different inventory")
      for i in [:count] do
        let some root := roots[next]? | throw (IO.userError "missing theorem")
        let some row := native.find? (globalName (i+1)) | throw (IO.userError "missing replay")
        if let .error err := specialize env root row then
          throw (IO.userError s!"{root.decl.name}: {err}")
        deps := deps + root.args.size
        next := next + 1
  unless next == roots.size do throw (IO.userError "different inventory")
  return deps

private def port (empty : Environment) (mod : Name) (frames : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := mod}] {}
  let (roots, wire) ← extract env mod
  if frames.isEmpty then IO.print wire; return 0
  let deps ← matchFrames env empty roots (frames.toArray.map System.FilePath.mk)
  IO.println s!"matched {roots.size} theorems {deps} typed parameters {mod}"
  return 0

-- Amortize loading a trusted, pinned set of oleans. The driver supplies
-- empty private per-module directories; it never publishes on any error.
private def batch (empty : Environment) (base : System.FilePath) (modules : List String)
    (checking : Bool) : IO UInt32 := do
  unless !modules.isEmpty && modules.all (fun s => s.startsWith "FormLang." &&
      s.toName.toString == s && s.toList.all (fun c => c.isAlphanum || c == '.' || c == '_')) do
    throw (IO.userError "invalid export inventory")
  initSearchPath (← findSysroot)
  let env ← importModules (modules.toArray.map fun s => {module := s.toName}) {}
  let mut status : UInt32 := 0
  for name in modules do
    try
      let dir := base / name
      let (roots, wire) ← extract env name.toName
      if checking then
        let paths := (← dir.readDir).filterMap fun f =>
          if f.path.extension == some "bin" then some f.path else none
        let deps ← matchFrames env empty roots (paths.qsort (fun p q => p.toString < q.toString))
        IO.println s!"matched {name} {roots.size} {deps}"
      else
        IO.FS.withFile (dir / "packet") .writeNew (fun h => h.putStr wire)
        IO.println s!"extracted {name} {roots.size}"
    catch ex =>
      IO.println s!"error {name} {(toString ex).replace "\n" " "}"
      status := 1
    (← IO.getStdout).flush
  return status

end TermReplay

-- One verdict per file. A failure never populates another file's environment.
def main (paths : List String) : IO UInt32 := do
  if paths.isEmpty then throw (IO.userError "usage: lean --run scripts/TermReplay.lean FRAME ...")
  let empty ← mkEmptyEnvironment 0
  if let ["--extract", mod] := paths then return ← TermReplay.port empty mod.toName []
  if let "--match" :: mod :: frame :: rest := paths then
    return ← TermReplay.port empty mod.toName (frame :: rest)
  if let mode :: dir :: modules := paths then
    if mode == "--extract-many" || mode == "--match-many" then
      return ← TermReplay.batch empty dir modules (mode == "--match-many")
  let mut status := 0
  for path in paths do
    match TermReplay.replay empty (← IO.FS.readBinFile path) with
    | .ok (count, proofs, _) => IO.println s!"ok {count} {proofs}"
    | .error (index, reason) =>
      IO.println s!"reject {index} {reason}"
      status := 1
  return status
