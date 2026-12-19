import FormLang.Machine.Sites
import FormLang.Machine.KernelSource
import FormLang.Machine.ReadSource

/-! Reconstruct the link map from declarations, not from ELF symbols. The
first walk uses only instruction lengths; e.g., either a short or a near
jump is a legitimate linker choice. After relocation the verifier re-fetches
every instruction, including the operands, condition codes and destinations.
No generated assembly or section-name information enters the comparison. -/
namespace FormLang.Machine.Proc

abbrev Symbol := String × Nat × Nat -- name, arity and address
abbrev Names := List (String × Nat)

/-- The raw ABI follows the fixed templates of Entry, independently checked
before use. The span of each optional inline primitive is charged to the
layout; the byte checks and the trust inventory must agree on its presence. -/
structure Raw where
  compact : Bool
  deriving Inhabited

def Raw.base (r : Raw) := if r.compact then 0x1006bf else 0x1006d3
def Raw.emit (r : Raw) := if r.compact then 0x1005b0 else 0x1005b5
def Raw.idle (r : Raw) := r.emit + 84
def Raw.halt (r : Raw) := r.emit + 46
def Raw.flush (r : Raw) := if r.compact then 0 else 0x100678
def Raw.entropy (r : Raw) := r.base - 74

def Raw.entries (r : Raw) : List Symbol :=
  let c := r.idle
  let s := r.entropy - 14
  [("kEnter",1,0x1004d1),("kCopy",3,0x1005a2)] ++
  (if r.compact then [] else [("kZero",2,0x1005a8)]) ++
  [("kFill",3,r.emit-8),("putByte",1,r.emit),("burstBytes",1,r.emit+17),
   ("debugBytes",3,r.emit+22),("kHalt",1,r.halt),("kIdle",0,c),
   ("kSetGS",1,c+4),("kGetGS",0,c+11),("kSetFS",1,c+20),("kGetFS",0,c+37),
   ("kClock",0,c+46),("readFault",0,c+56),("kRoot",0,c+60),("kInvalidate",1,c+64),
   ("kPrefix",3,c+68)] ++
  (if r.compact then [] else [("kVacant",2,c+89)]) ++
  [("kSetWords",3,if r.compact then s-10 else s-13)] ++
  (if r.compact then [] else [("kFlush",0,r.flush)]) ++
  [("kSwitch",1,s),("kSaveFP",1,s+4),("kLoadFP",1,s+9),
   ("getEntropy",2,r.entropy),("wallRead",1,r.base-7)]

def Raw.ports (r : Raw) := r.entries.map fun (_,n,p) => (p,n)

/-- Source position saved before final relocation. Labels belong to the
procedure, not to the namespace shared by calls and data declarations. -/
structure Pending where
  owner : String
  pc : Nat
  fall : Nat
  line : Line
  deriving Repr, Inhabited

structure Layout where
  names : List Symbol
  globals : Names
  labels : List ((String × String) × Nat)
  deriving Inhabited

def named (tab : List (String × α)) (n : String) : Except String α := do
  let some a := tab.lookup n | throw s!"undefined name: {n}"
  return a

def Layout.function (l : Layout) (n : String) (arity : Nat) : Except String Nat := do
  let (k,q) ← named l.names n
  if k != arity then throw s!"call arity: {n}"
  return q

def Layout.label (l : Layout) (owner n : String) : Except String Nat := do
  let some q := l.labels.lookup (owner,n) | throw s!"unbound label: {owner}.{n}"
  return q

def resolve (l : Layout) (b : Pending) : Except String Site := do
  let stmt ← match b.line with
    | .plain s => pure s
    | .addr d g => pure (.addr d (← named l.globals g))
    | .jump n => pure (.jump (← l.label b.owner n))
    | .branch c x y n => pure (.branch c x y (← l.label b.owner n))
    | .call n vs _ => pure (.call (← l.function n vs.length) vs)
    | .mark _ => throw "unconsumed label"
  return ⟨b.owner, b.pc, b.fall, stmt⟩

/-- Successful source relocation cannot silently rename a call, change its
arguments, send a jump to a foreign procedure or change a non-relocated op. -/
def Linked (l : Layout) (b : Pending) (s : Site) : Prop :=
  (s.owner,s.pc,s.fall) = (b.owner,b.pc,b.fall) ∧
  match b.line with
  | .plain x => s.stmt = x
  | .addr d g => ∃ a, l.globals.lookup g = some a ∧ s.stmt = .addr d a
  | .jump n => ∃ p, l.labels.lookup (b.owner,n) = some p ∧ s.stmt = .jump p
  | .branch c x y n => ∃ p, l.labels.lookup (b.owner,n) = some p ∧ s.stmt = .branch c x y p
  | .call n vs _ => ∃ p, l.names.lookup n = some (vs.length,p) ∧ s.stmt = .call p vs
  | .mark _ => False

theorem named_ok {tab : List (String × α)} {n x} (h : named tab n = .ok x) :
    tab.lookup n = some x := by
  unfold named at h
  cases e : tab.lookup n <;> simp [e, pure, Except.pure, throw] at h
  exact congrArg some h

def blocks (l : Layout) (bs : List Pending) : Except String (List Site) := bs.mapM (resolve l)

private def count : Line → Nat
  | .mark _ => 0
  | .plain s => (lower s).cost
  | .addr .. => 2
  | .jump .. => 1
  | .branch .. => 4
  | .call _ vs _ => vs.length + 1

private def sizeLine (code : Code) (owner : String) (p : Nat) (line : Line) : Except String Pending := do
  let mut q := p
  for _ in [:count line] do
    let some (_,fall) := code.fetch q | throw s!"{owner}: invalid instruction at {q} ({repr line})"
    q := fall
  return ⟨owner,p,q,line⟩

/-- First pass shared by bare and Linux links. Only decoded widths determine
    addresses here. A second pass validates the full instruction semantics. -/
def place (code : Code) (d : Definition) (start : Nat)
    (marks : List ((String × String) × Nat)) (sites : List Pending) :
    Except String (Nat × List ((String × String) × Nat) × List Pending) := do
  let mut pc := start
  let mut labels := marks
  let mut pending := sites
  let enter ← sizeLine code d.name pc (.plain (.enter d.arity d.slots))
  pending := enter :: pending
  pc := enter.fall
  for l in d.body do
    if let .mark label := l then
      let k := (d.name,label)
      if (List.lookup k labels).isSome then throw s!"duplicate label: {d.name}.{label}"
      labels := (k,pc) :: labels
    else
      let row ← sizeLine code d.name pc l
      pending := row :: pending
      pc := row.fall
      if let .call _ _ (some i) := l then
        let post ← sizeLine code d.name pc (.plain (.capture i))
        pending := post :: pending
        pc := post.fall
  return (pc, labels, pending)

def pack (f : File) (modules : List Module) : Except String Names := do
  let mut ro := 0x121000
  let mut rw := 0x124000
  -- Build.form defines these two absolute names as the starts of the
  -- third and fourth load segments validated by BootElf.accept.
  let mut names : Names := [("__fk_ro",0x121000),("__fk_rw",0x122000)]
  for m in modules do
    for (n,bytes) in m.strings do
      let data := bytes.push 0
      let loc := ro - 0xff000
      if ro + data.size > 0x121368 || f.extract loc (loc + data.size) != data then
        throw s!"wrong literal data: {n}"
      names := (n,ro)::names
      ro := ro + data.size
    for (n,size) in m.spaces do
      rw := Source.alignUp rw 4096
      if size == 0 || rw + size > 0x1b7008 then throw s!"wrong data span: {n}"
      names := (n,rw)::names
      rw := rw + size
  if rw != 0x1b7008 || ro != 0x121365 || (names.map Prod.fst).eraseDups.length != names.length then
    throw s!"kernel data layout: {ro}, {rw}"
  return names

structure Program where
  raw : Raw
  layout : Layout
  rows : List Pending
  deriving Inhabited

def prepareLink (inputs : Inputs) (f : File) : Except String Program := do
  if !inputs.uniqueNames then throw "duplicate procedure or primitive"
  let raw : Raw := ⟨inputs.trusted.length == 23⟩
  unless raw.entries.map (fun (n,a,_) => (n,a)) == inputs.trusted do throw "unrecognized raw ABI"
  let modules ← inputs.sources.mapM fun (name,src) => do
    match readModule src (name == "Entry") with
    | .ok m => pure m
    | .error e => throw s!"{name}: {e}"
  let decls := modules.flatMap Module.functions
  if decls.map (fun d => (d.name,d.arity)) != inputs.ordinary then throw "source/profile disagreement"
  let globals ← pack f modules
  let code := text f
  let mut pc := raw.base
  let mut names := raw.entries
  let mut labels := []
  let mut pending := []
  for d in decls do
    names := (d.name,d.arity,pc) :: names
    let (next,marks,sites) ← place code d pc labels pending
    pc := next
    labels := marks
    pending := sites
  if pc != code.limit then throw s!"procedure span ends at {pc}, expected {code.limit}"
  return ⟨raw,⟨names,globals,labels⟩,pending.reverse⟩

end FormLang.Machine.Proc
