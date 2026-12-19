import FormLang.Machine.Plan

namespace FormLang.Machine.Proc

structure Inputs where
  sources : List (String × List String)
  trusted : List (String × Nat)
  ordinary : List (String × Nat)

def Inputs.uniqueNames (i : Inputs) : Bool :=
  decide ((i.trusted ++ i.ordinary).map Prod.fst).Nodup

/-- No ordinary implementation can shadow a trusted name, even at another arity. -/
theorem Inputs.noShadow {i : Inputs} (ok : i.uniqueNames = true)
    {n : String} {a b : Nat} (h : (n,a) ∈ i.trusted) : (n,b) ∉ i.ordinary := by
  simp only [uniqueNames, decide_eq_true_eq, List.map_append, List.nodup_append] at ok
  intro other
  exact ok.2.2 n (List.mem_map.mpr ⟨_, h, rfl⟩) n (List.mem_map.mpr ⟨_, other, rfl⟩) rfl

namespace KernelSource

private def requireRow (ok : Bool) (context : String) : IO Unit := do
  unless ok do throw <| IO.userError s!"invalid kernel inventory: {context}"

private def rows (text : String) : List (List String) :=
  (text.splitOn "\n").filterMap fun line =>
    let words := (line.trimAscii.toString.splitToList Char.isWhitespace).filter (· != "")
    if words.isEmpty || line.trimAscii.startsWith "#" then none else some words

private def safe (s : String) : Bool :=
  s.toList.head?.any Char.isAlpha && s.toList.all (fun c => c.isAlphanum || c == '_')

private def pin (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

private abbrev Files := List (String × String)

/-- Only completed dependencies are shared between sibling imports. -/
private partial def visit (dir : System.FilePath) (stack : List String) (done : Files)
    (name : String) : IO Files := do
  requireRow (safe name && !stack.contains name) s!"import {name} from {stack}"
  if done.any (·.1 == name) then return done
  let text ← IO.FS.readFile (dir / (name ++ ".form"))
  let mut result := done
  for row in rows text do
    match row with
    | ["import", dep] => result ← visit dir (name :: stack) result dep
    | "import" :: _ => throw <| IO.userError s!"malformed import in {name}"
    | _ => pure ()
  return result ++ [(name, text)]

/-- Strict, topologically ordered source closure, including the named root. -/
def closure (dir : System.FilePath) (name : String) : IO (List String) := do
  return (← visit dir [] [] name).map Prod.snd

private def builder (dir : System.FilePath) : IO (List String) := do
  let lines := rows (← IO.FS.readFile (dir / "Build.form"))
  let ["string" :: "modules" :: header :: rest] := lines.filter (·.take 2 == ["string", "modules"])
    | throw <| IO.userError "expected one builder inventory"
  requireRow (header.startsWith "\"2:" && pin (header.drop 3).toString) header
  let some last := rest.getLast? | throw <| IO.userError "empty builder inventory"
  let names := rest.dropLast ++ [(last.dropEnd 1).toString]
  requireRow (last.endsWith "\"" && names.head? == some "Entry" && names.all safe &&
    names.eraseDups == names) "builder modules"
  return names

private def signature (name number : String) : IO (String × Nat) := do
  let some n := number.toNat? | throw <| IO.userError s!"bad arity for {name}"
  requireRow (safe name && n <= 6 && toString n == number) name
  return (name, n)

private def witness (decls : List (String × String)) (kind name : String) : IO Unit :=
  requireRow (decls.contains (kind, name)) s!"missing {kind} {name}"

end KernelSource
open KernelSource

/-- Read the linked profile, not a directory glob. Pin authentication and proof
checking belong to the native builder. Procedure bodies are read separately. -/
def readInputs (dir : System.FilePath) : IO Inputs := do
  let names ← builder dir
  let ["architecture", "2"] :: profile := rows (← IO.FS.readFile (dir / "Architecture.form"))
    | throw <| IO.userError "expected architecture 2"
  let mut sources : List (String × List String) := []
  let mut trusted := []
  let mut ordinary := []
  let mut exports := []
  let mut decls := []
  let mut current := ""
  let mut pending := ""
  let mut flow := ""
  let mut proofs : List String := []
  for row in profile do
    let context := String.intercalate " " row
    match row with
    | ["module", name, hash] =>
      requireRow (pending.isEmpty && names[sources.length]? == some name && pin hash) context
      let texts ← closure dir name
      let lines := texts.flatMap rows
      requireRow (lines.filter (·.head? == some "system") == [["system", "implements", "Architecture"]]) name
      decls := lines.filterMap fun r => match r with
        | k :: n :: _ => if k == "def" || k == "theorem" then some (k,n) else none
        | _ => none
      if name == "Entry" then
        exports := lines.filterMap fun r => match r with
          | ["machine", ".globl", sym] => some sym
          | _ => none
      sources := sources ++ [(name, texts)]
      current := name
      flow := ""
      proofs := []
    | ["trust", n, a] =>
      requireRow (current == "Entry") context
      trusted := trusted ++ [← signature n a]
    | "proc" :: n :: a :: _effects :: _ =>
      requireRow (!current.isEmpty && current != "Entry" && pending.isEmpty) context
      ordinary := ordinary ++ [← signature n a]
      pending := n
      flow := ""
    | "flow" :: n :: plan :: _ =>
      requireRow (pending == n && plan == "Plan_" ++ n) context
      witness decls "def" plan
      pending := ""
      flow := n
    | "cut" :: n :: label :: plan :: _ =>
      requireRow (flow == n && plan == "Plan_" ++ n ++ "_" ++ label && !proofs.contains plan) context
      witness decls "def" plan
      proofs := plan :: proofs
    | ["result", n, spec, proof] =>
      requireRow (pending == n && spec == "Spec_" ++ n && proof == "Result_" ++ n) context
      witness decls "def" spec
      witness decls "theorem" proof
      pending := ""
    | "law" :: law :: ":" :: _ :: _ =>
      requireRow (pending.isEmpty && !proofs.contains law) context
      witness decls "theorem" law
      proofs := law :: proofs
      flow := ""
    | _ => throw <| IO.userError s!"bad architecture row: {context}"
  requireRow (sources.map Prod.fst == names && pending.isEmpty) "incomplete profile"
  requireRow (exports == "_start" :: trusted.map (fun (n,a) => s!"fk_{a}_{n}")) "Entry exports"
  let inputs : Inputs := { sources, trusted, ordinary }
  requireRow inputs.uniqueNames "duplicate function"
  return inputs

end FormLang.Machine.Proc
