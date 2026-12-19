import FormLang.Machine.ReadSource

namespace FormLang.Machine.ExecSource

structure UnitInfo where
  m : Proc.Module
  raw : List (String × Nat)
  -- Number of preceding procedures at each explicit machine insertion.
  gaps : List (Nat × Option String)

private def uncomment : List Char → Bool → List Char
  | [], _ => []
  | c :: cs, quoted =>
    if c == '#' && !quoted then []
    else c :: uncomment cs (if c == '"' then !quoted else quoted)

def lines (source : String) : List String :=
  ((source.splitOn "\n").map fun s =>
    (String.ofList (uncomment s.toList false)).trimAscii.toString).filter (!·.isEmpty)

/-- Explicit assembly label, also used by user-mode signal callbacks. -/
def anchor (row : String) : Option String := do
  let ["machine", label] := Proc.Source.tokens row | none
  guard (label.endsWith ":")
  return (label.dropEnd 1).toString

/-- Only a standalone helper label defines a symbol, never a call or directive. -/
def rawLabel (row : String) : Option (String × Nat) := do
  let "fk" :: digits :: parts := (← anchor row).splitOn "_" | none
  let name := String.intercalate "_" parts
  guard (!name.isEmpty && name.toList.all fun c => c.isAlphanum || c == '_')
  return (name, ← digits.toNat?)

def names (u : UnitInfo) := u.m.functions.map (·.name) ++ u.raw.map Prod.fst

def isImport (row : String) : Bool :=
  match Proc.Source.tokens row with
  | ["import", _] => true
  | _ => false

/-- Declaration procedures (including trailing policies) are hoisted in
    expansion order, before any top-level machine/proc rows. -/
def declaration (row : String) : Bool :=
  match Proc.Source.tokens row with
  | _ :: "=" :: _ => false
  | x :: _ => ["policy","dispatch","word","layout","bitlayout","mask"].contains x
  | [] => false

def initialRows (base : Proc.Source.Input) (rows : List String) :=
  (rows.filter declaration).foldlM Proc.Source.declaration base

def parsed (base : Proc.Source.Input) (rows : List String) : Except String Proc.Source.Input := do
  Proc.Source.executable (← initialRows base rows) (rows.filter (!declaration ·)) true

def windows (a : Proc.Source.Input) (rows : List String) := Id.run do
  let mut n := a.output.functions.length - (rows.filter (fun s => (Proc.Source.tokens s).head? == some "proc")).length
  let mut gs := []
  for r in rows do
    match Proc.Source.tokens r with
    | "proc" :: _ => n := n + 1
    | "machine" :: _ => gs := (n,anchor r)::gs
    | _ => pure ()
  return gs.reverse

def readFrom (initial : Proc.Source.Input) (source : String) : Except String UnitInfo :=
  match (lines source).dropWhile isImport with
  | "system" :: rows =>
    match parsed initial rows with
    | .error e => .error e
    | .ok a =>
      let u : UnitInfo := ⟨a.output, rows.filterMap rawLabel, windows a rows⟩
      if (names u).Nodup then .ok u else .error "duplicate procedure or helper"
  | _ => .error "expected standalone system header"

theorem readFrom_exact {initial : Proc.Source.Input} {source : String} {u : UnitInfo} (h : readFrom initial source = .ok u) :
    ∃ rows a, (lines source).dropWhile isImport = "system" :: rows ∧
      parsed initial rows = .ok a ∧ u.m = a.output ∧
      u.raw = rows.filterMap rawLabel ∧ u.gaps = windows a rows ∧ (names u).Nodup := by
  unfold readFrom at h
  split at h <;> try contradiction
  rename_i rows hr
  split at h <;> try contradiction
  rename_i a ha
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact ⟨rows, a, hr, ha, rfl, rfl, rfl, by assumption⟩

/-- Root only. Import resolution is external to the standalone syntax. -/
def read (source : String) : Except String UnitInfo := readFrom {} source

theorem read_exact {source : String} {u : UnitInfo} (h : read source = .ok u) :
    ∃ rows a, (lines source).dropWhile isImport = "system" :: rows ∧
      parsed {} rows = .ok a ∧ u.m = a.output ∧
      u.raw = rows.filterMap rawLabel ∧ u.gaps = windows a rows ∧ (names u).Nodup :=
  readFrom_exact h

/-- Dependencies supplied in expansion order, excluding the root. -/
def dependencies (deps : List String) : Except String Proc.Source.Input := do
  let mut initial : Proc.Source.Input := {}
  for dep in deps do
    let (a, sys) ← Proc.Source.process initial dep false
    if sys then throw "executable dependency"
    initial := a
  return initial

def readWith (deps : List String) (source : String) : Except String UnitInfo :=
  match dependencies deps with
  | .error e => .error e
  | .ok initial => readFrom initial source

theorem readWith_exact {deps : List String} {source : String} {u : UnitInfo}
    (h : readWith deps source = .ok u) :
    ∃ initial rows a, dependencies deps = .ok initial ∧
      (lines source).dropWhile isImport = "system" :: rows ∧
      parsed initial rows = .ok a ∧ u.m = a.output ∧
      u.raw = rows.filterMap rawLabel ∧ u.gaps = windows a rows ∧ (names u).Nodup := by
  unfold readWith at h
  split at h <;> try contradiction
  rename_i initial hi
  obtain ⟨rows, a, facts⟩ := readFrom_exact h
  exact ⟨initial, rows, a, hi, facts⟩

end FormLang.Machine.ExecSource
