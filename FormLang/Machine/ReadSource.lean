import FormLang.Machine.Plan

namespace FormLang.Machine.Proc
namespace Source

/- The reader consumes the line-oriented release subset. It neither resolves
imports nor checks the proof language. Generated declarations use the same
slot allocator and statement reader as explicit procedures. -/

abbrev E := Except String
abbrev Constants := List (String × Word)

def tokens (s : String) := (s.split Char.isWhitespace).toList.map String.Slice.toString |>.filter (!·.isEmpty)

def number (s : String) : E Nat := do
  let hex := s.startsWith "0x"
  let ds := if hex then s.toList.drop 2 else s.toList
  if ds.isEmpty then throw s
  let mut v := 0
  for c in ds do
    let d := if c.isDigit then c.toNat - 48 else if hex && 'a' ≤ c.toLower && c.toLower ≤ 'f' then c.toLower.toNat - 87 else 16
    if d ≥ 16 then throw ("bad literal or unknown operand: " ++ s)
    v := v * (if hex then 16 else 10) + d
    if v ≥ 2^64 then throw s
  return v

def literal (cs : Constants) (s : String) : E Word := do
  if let some v := cs.lookup s then return v
  return UInt64.ofNat (← number s)

def operation : String → E Op
  | "+" => pure .add | "-" => pure .sub | "-%" => pure .wrap
  | "*" => pure .mul | "/" => pure .div | "%" => pure .rem
  | "&" => pure .band | "|" => pure .bor | "^" => pure .bxor
  | "<<" => pure .shl | ">>" => pure .shr
  | s => throw ("operator " ++ s)

def comparison : String → E Test
  | "==" => pure .eq | "!=" => pure .ne | "<" => pure .lt | ">" => pure .gt
  | "<=" => pure .le | ">=" => pure .ge | s => throw s

def width : String → E Width
  | "8" => pure .b | "16" => pure .half | "32" => pure .d | "64" => pure .q
  | s => throw ("width " ++ s)

def disp (cs : Constants) : List String → E Word
  | [] => pure 0
  | [x] => literal cs x
  | xs => throw (String.intercalate " " xs)

def operand (cs : Constants) (slots : List String) (s : String) : E Val := do
  if slots.contains s then return .slot (slots.idxOf s)
  return .lit (← literal cs s)

theorem local_operand (cs : Constants) (slots : List String) (s : String) (h : s ∈ slots) :
    operand cs slots s = .ok (.slot (slots.idxOf s)) := by
  simp [operand, h, pure, Except.pure]

theorem operand_slot_bound (cs : Constants) (slots : List String) (s : String) (i : Nat)
    (h : operand cs slots s = .ok (.slot i)) : i < slots.length := by
  by_cases hs : s ∈ slots
  · rw [local_operand cs slots s hs] at h
    cases h
    exact List.idxOf_lt_length_iff.mpr hs
  · cases he : literal cs s <;> simp [operand, hs, he, bind, Except.bind, pure, Except.pure] at h

def statement (cs : Constants) (slots : List String) (ts : List String) : E Line := do
  let val := operand cs slots
  let bad : E Line := throw ("statement: " ++ String.intercalate " " ts)
  match ts with
  | dst :: "=" :: rhs =>
    unless slots.contains dst do throw ("destination " ++ dst)
    let i := slots.idxOf dst
    match rhs with
    | "call" :: f :: xs => return .call f (← xs.mapM val) (some i)
    | ["addr", sym] => return .addr i sym
    | [x] => return .plain (.assign i (← val x))
    | op :: x :: rest =>
      if op.startsWith "load" then
        return .plain (.load i (← width (op.drop 4).toString) (← val x) (← disp cs rest))
      let [y] := rest | bad
      return .plain (.binary i (← operation x) (← val op) (← val y))
    | _ => bad
  | ["return", x] => return .plain (.leave (← val x))
  | ["goto", l] => return .jump l
  | ["if", x, op, y, "goto", l] => return .branch (← comparison op) (← val x) (← val y) l
  | "call" :: f :: xs => return .call f (← xs.mapM val) none
  | op :: x :: y :: rest =>
    unless op.startsWith "store" do return ← bad
    return .plain (.store (← width (op.drop 5).toString) (← val x) (← val y) (← disp cs rest))
  | [l] => if l.endsWith ":" && l.length > 1 then return .mark (l.dropEnd 1).toString else bad
  | _ => bad

structure Input where
  cs : Constants := []
  output : Module := {}

def defineProc (a : Input) (name : String) (params vars : List String) (rows : List (List String)) : E Input := do
  let slots := params ++ vars
  if params.length > 6 || slots.length > 120 || slots.eraseDups != slots || rows.isEmpty then throw name
  let lines ← rows.mapM (statement a.cs slots)
  let f : Definition := ⟨name, params.length, slots.length, lines⟩
  return {a with output.functions := a.output.functions ++ [f]}

def constant (a : Input) (name : String) (rhs : List String) : E Input := do
  let v ← match rhs with
    | [x] => literal a.cs x
    | [x, op, y] => do
      unless ["&", "|", "^"].contains op do throw op
      let some v := (← operation op).apply (← literal a.cs x) (← literal a.cs y) | throw name
      pure v
    | _ => throw name
  return {a with cs := (name, v) :: a.cs}

def executable (a : Input) (rows : List String) (entry : Bool) : E Input := do
  let mut out := a
  let mut active : Option (String × List String) := none
  let mut vars := []
  let mut body := []
  for row in rows do
    let ts := tokens row
    if let some (name, ps) := active then
      match ts with
      | ["end"] =>
        out ← defineProc out name ps vars body.reverse
        active := none
        vars := []
        body := []
      | "local" :: xs =>
        if !body.isEmpty || xs.isEmpty then throw row
        vars := vars ++ xs
      | _ => body := ts :: body
    else
      match ts with
      | "proc" :: name :: ps => active := some (name, ps)
      | "const" :: name :: rhs => out ← constant out name rhs
      | ["space", name, n] => out := {out with output.spaces := out.output.spaces ++ [(name, ← number n)]}
      | "string" :: name :: _ =>
        let [pre, s, post] := row.splitOn "\"" | throw row
        if tokens pre != ["string", name] || !post.isEmpty || s.contains '\\' then throw row
        out := {out with output.strings := out.output.strings ++ [(name, s.toUTF8.data)]}
      | "machine" :: _ :: _ => unless entry do throw row
      | _ => throw row
  if active.isSome then throw "missing end"
  return out

def alignUp (n w : Nat) := (n+w-1)/w*w

def layoutFields (a : Input) (name : String) (bits : Bool) (start : Nat) (fields : List (List String)) : E Input := do
  let mut pos := start
  let mut align := 1
  let mut cs := a.cs
  for field in fields do
    let [key, ":", dim] := field | throw name
    let w ← number dim
    if w == 0 || (if bits then pos+w > 64 else ![1,2,4,8].contains w) then throw dim
    let k := name ++ "_" ++ key
    if bits then
      cs := (k ++ "_mask", UInt64.ofNat ((2^w-1)*2^pos)) :: (k ++ "_width", UInt64.ofNat w) :: cs
    else
      pos := alignUp pos w
      align := max align w
    cs := (k, UInt64.ofNat pos) :: cs
    pos := pos+w
  return {a with cs := (name ++ "_size", UInt64.ofNat (alignUp pos align)) :: cs}

def policyProc (a : Input) (name : String) (keys : List (List String)) : E Input := do
  let mut mask := 0
  for row in keys do
    let [k] := row | throw name
    let i ← number k
    if i ≥ 64 then throw k
    mask := mask ||| (2^i : Nat)
  defineProc a name ["arg"] ["mask"] [["if","arg",">=","64","goto","miss"],
    ["mask","=",toString mask],["mask","=","mask",">>","arg"],["mask","=","mask","&","1"],
    ["return","mask"],["miss:"],["return","0"]]

def dispatchProc (a : Input) (name : String) (groups : List (List String)) : E Input := do
  let table := name ++ "_Table"
  let mut bytes : Array UInt8 := Array.replicate 512 48
  let mut cs := (name ++ "_Miss", (0 : Word)) :: a.cs
  for group in groups, tag in [1:groups.length+1] do
    let label :: ":" :: ks := group | throw name
    if ks.isEmpty || tag > 40 then throw label
    cs := (name ++ "_" ++ label, UInt64.ofNat tag) :: cs
    for k in ks do
      let i ← number k
      if bytes[i]? != some 48 then throw k
      bytes := bytes.set! i (UInt8.ofNat (48+tag))
  defineProc {a with cs, output.strings := a.output.strings ++ [(table, bytes)]} name ["arg"] ["ptr"]
    [["if","arg",">=","512","goto","miss"],["ptr","=","addr",table],["ptr","=","ptr","+","arg"],
     ["ptr","=","load8","ptr"],["ptr","=","ptr","-","48"],["return","ptr"],["miss:"],["return","0"]]

def declaration (a : Input) (text : String) : E Input := do
  let ts := tokens text
  match ts with
  | [] => return a
  | kind :: name :: rest =>
    if ["def","theorem","inductive","structure","import"].contains kind then return a
    if kind == "mask" then return ← constant a name rest
    let [header, body] := (String.intercalate " " (name :: rest)).splitOn " where " | throw text
    let params := (tokens header).drop 1
    let rows := (body.splitOn ";").map tokens
    match kind, params with
    | "layout", [] => layoutFields a name false 0 rows
    | "layout", ["at", n] => layoutFields a name false (← number n) rows
    | "bitlayout", [] => layoutFields a name true 0 rows
    | "policy", [] | "policy", ["within", _] => policyProc a name rows
    | "dispatch", [] => dispatchProc a name rows
    | "word", ps =>
      let vars ← rows.dropLast.mapM fun r => match r with
        | x :: "=" :: _ => pure x
        | _ => throw text
      unless rows.getLast?.map List.head? == some (some "return") do throw text
      defineProc a name ps vars rows
    | _, _ => throw text
  | _ => throw text

def clean (line : String) := ((line.splitOn "#").headD "").trimAsciiEnd.toString

def process (a : Input) (source : String) (entry : Bool) : E (Input × Bool) := do
  let lines := ((source.splitOn "\n").map clean).filter (!·.isEmpty)
  let mut pending := ""
  let mut out := a
  let mut sys := false
  let mut rows := []
  for line in lines do
    if sys then rows := line.trimAscii.toString :: rows
    else if line.startsWith " " || line.startsWith "\t" then pending := pending ++ " " ++ line.trimAscii.toString
    else
      out ← declaration out pending
      pending := ""
      if line == "system implements Architecture" || line == "system" then sys := true
      else pending := line
  out ← declaration out pending
  return (← executable out rows.reverse entry, sys)

end Source

/-- Dependencies in expansion order followed by the executable root. Only
the root may contain machine rows, and only when designated as Entry. -/
def readModule (sources : List String) (entry : Bool) : Except String Module := do
  let root :: deps := sources.reverse | throw "empty closure"
  let mut a : Source.Input := {}
  for dep in deps.reverse do
    let (next, sys) ← Source.process a dep false
    if sys then throw "executable dependency"
    a := next
  let (out, sys) ← Source.process a root entry
  unless sys do throw "missing system header"
  return out.output

end FormLang.Machine.Proc
