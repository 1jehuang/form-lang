import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ProofPlan
import FormLang.Stage1.Run

/-!
# Cut points of the module splitter

These local interfaces separate the proof of the root scan, linked trie,
rule search and premise expansion. Each operation constructs a named path
and its frame. The splitter starts with arbitrary scratch, not an initialized
trie, a declaration table, or a proposed result in RAM.
-/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost

/-- Root begins just past the first NUL. -/
abbrev rootBase (imp : Cells) := 8500000 + imp.length + 1

def lines (ds : List Decl) := [10].intercalate (ds.map Decl.line)

def namesText (ds : List Decl) := [10].intercalate (ds.map Decl.name)

def nameSize (ds : List Decl) := (ds.map (fun d => d.name.length)).sum

def preamble (src : Source) := src.language :: (src.program ++ [0])

structure RootInput (imp root : Cells) (s : St) : Prop where
  data : At s.mem (rootBase imp) (root ++ [0])
  base : s.mem 5006 = 8500000
  seen : s.mem 5001 = 0
  mode : s.regs R.mode = 0
  kind : s.regs R.kind = 1
  rootPtr : s.regs R.root = rootBase imp
  line : s.regs R.line = rootBase imp
  stop : s.regs R.end = rootBase imp + root.length

structure RootDone (imp root : Cells) (src : Source) (s t : St) : Prop where
  run : Run B.row s B.row t
  program : At t.mem 1048576 (preamble src)
  out : t.regs R.out = 1048576 + (preamble src).length
  localPtr : t.mem 5002 = rootBase imp + root.length - (lines src.locals).length
  mode : t.regs R.mode = 1
  line : t.regs R.line = 8500000
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  heap : t.regs R.heap = s.regs R.heap
  frame : ∀ a, a ≠ 5001 → a ≠ 5002 →
    (a < 1048576 ∨ 1048576 + (preamble src).length ≤ a) → t.mem a = s.mem a

/-- The second traversal visits only real declarations. -/
structure Header (line : Cells) (s t : St) : Prop where
  run : Run B.row s B.header t
  mem : t.mem = s.mem
  stop : t.regs R.stop = s.regs R.line + line.length
  p : t.regs R.p = s.regs R.line + (token line).length
  key : t.regs R.key = 1651430 ↔ token line = ascii "def"
  regs : ∀ r, r ≠ R.stop → r ≠ R.p → r ≠ R.ch → r ≠ R.start → r ≠ R.key →
    t.regs r = s.regs r

structure RootAPI : Prop where
  run : ∀ {imp root src s}, Parsed true imp root src → RootInput imp root s →
    ∃ t, RootDone imp root src s t
  header : ∀ {line d sep} {s : St}, read line = some d →
    (∀ c ∈ line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127) → (sep = 10 ∨ sep = 0) →
    At s.mem (s.regs R.line) (line ++ [sep]) → s.regs R.mode ≠ 0 → ∃ t, Header line s t

/-- Only the root link, six-word nodes and earlier goal spans are visible
through a trie. In particular publishing a record cannot affect lookup. -/
structure TableFrame (s t : St) : Prop where
  heap : t.regs R.heap = s.regs R.heap
  root : t.mem 5000 = s.mem 5000
  nodes : ∀ a, 3700000 ≤ a → a < 8500000 → t.mem a = s.mem a
  data : ∀ a, 8500000 ≤ a → a < 9286434 → t.mem a = s.mem a

structure Fresh (n rest : Cells) (s t : St) : Prop where
  run : Run B.name_space s B.punctuation t
  regs : ∀ r, r ≠ R.p → r ≠ R.ch → r ≠ R.node → r ≠ R.link → r ≠ R.start → r ≠ R.heap →
    t.regs r = s.regs r
  frame : ∀ a, a ≠ 5000 → (a < 3700000 ∨ 8500000 ≤ a) → t.mem a = s.mem a
  colon : t.mem (t.regs R.p) = 58
  start : 8500000 ≤ t.regs R.start
  name : At t.mem (t.regs R.start) n
  link : t.regs R.link = t.regs R.start + n.length
  punct : t.regs R.link ≤ t.regs R.p
  body : At t.mem (t.regs R.p + 1) rest
  stop : t.regs R.p + 1 + rest.length = s.regs R.stop
  node : 3700000 ≤ t.regs R.node ∧ t.regs R.node + 6 ≤ 8500000
  free : t.mem (t.regs R.node + 3) = 0

structure Used (g rest : Cells) (s t : St) : Prop where
  run : Run B.name_space s B.punctuation t
  regs : ∀ r, r ≠ R.p → r ≠ R.ch → r ≠ R.node → r ≠ R.link → r ≠ R.start →
    t.regs r = s.regs r
  mem : t.mem = s.mem
  punct : t.mem (t.regs R.p) = 59
  stop : t.regs R.p + 1 + rest.length = s.regs R.stop
  tail : At t.mem (t.regs R.p + 1) rest
  pos : s.regs R.p ≤ t.regs R.p
  goal : At t.mem (t.mem (t.regs R.node + 4)) g
  start : 8500000 ≤ t.mem (t.regs R.node + 4)
  link : t.mem (t.regs R.node + 5) = t.mem (t.regs R.node + 4) + g.length
  bound : t.mem (t.regs R.node + 5) ≤ 9286434
  nonempty : g ≠ []

/-- A marked identifier is not yet an earlier theorem. The last two words
are filled only after dependency resolution, by the two stores at `goal`. -/
structure TrieAPI where
  Live : List Decl → St → Prop
  Marked : List Decl → Cells → Nat → St → Prop
  init : ∀ {s : St}, s.mem 5000 = 0 → s.regs R.heap = 3700000 → Live [] s
  live_frame : ∀ {prior s t}, Live prior s → TableFrame s t → Live prior t
  marked_frame : ∀ {prior n node s t}, Marked prior n node s → TableFrame s t →
    Marked prior n node t
  fresh : ∀ {prior xs n rest} {s : St}, Live prior s → n ∉ prior.map Decl.name →
    nameSize prior + n.length ≤ 786432 → readName xs 58 = some (n,rest) →
    8500000 ≤ s.regs R.p → s.regs R.p + xs.length = s.regs R.stop →
    s.regs R.stop ≤ 9286433 → At s.mem (s.regs R.p) xs →
    ∃ t, Fresh n rest s t ∧ Marked prior n (t.regs R.node) (store t (t.regs R.node + 3) 1)
  use : ∀ {prior n node xs dep g rest} {s : St}, Marked prior n node s →
    Earlier prior dep g → readName xs 59 = some (dep,rest) →
    8500000 ≤ s.regs R.p → s.regs R.p + xs.length = s.regs R.stop →
    s.regs R.stop ≤ 9286433 → At s.mem (s.regs R.p) xs → ∃ t, Used g rest s t
  close : ∀ {prior d node s}, Marked prior d.name node s →
    (d.rule = .term ∨ d.rule = .affine) → Live (d :: prior) s
  publish : ∀ {prior n node line} {p : Logic} {lo hi} {s : St}, Marked prior n node s →
    8500000 ≤ lo → hi = lo + p.goal.length → hi ≤ 9286434 → p.goal ≠ [] →
    At s.mem lo p.goal → Live (⟨n,line,.logic p⟩ :: prior)
      (store (store s (node + 4) lo) (node + 5) hi)

/-- Exact nonempty goal slice, plus the remaining script, including leading
spaces before the first `use` or tactic. -/
structure LogicSlice (p : Logic) (s : St) : Prop where
  goal : At s.mem (s.regs R.target) p.goal
  nonempty : p.goal ≠ []
  lo : 8500000 ≤ s.regs R.target
  split : s.regs R.split = s.regs R.target + p.goal.length
  hi : s.regs R.split ≤ s.regs R.proof
  script : ∃ args, At s.mem (s.regs R.proof) args ∧ s.regs R.proof + args.length = s.regs R.stop ∧
    Uses (args.splitOn 59) p.uses p.tactics

structure Classified (r : Rule) (s t : St) : Prop where
  run : Run B.statement_space s (if r = .term then B.term else B.job) t
  mem : t.mem = s.mem
  regs : ∀ i, i ≠ R.p → i ≠ R.ch → i ≠ R.key → i ≠ R.kind → i ≠ R.start →
    i ≠ R.target → i ≠ R.split → i ≠ R.proof → t.regs i = s.regs i
  affine : r = .affine → t.regs R.kind = 5
  logic : ∀ p, r = .logic p → t.regs R.kind = 4 ∧ LogicSlice p t

structure RuleAPI : Prop where
  run : ∀ {body r} {s : St}, classify body = some r → (∀ c ∈ body, 1 ≤ c ∧ c ≤ 127) →
    s.regs R.line < s.regs R.p → 8500000 ≤ s.regs R.p →
    At s.mem (s.regs R.p) body → s.regs R.p + body.length = s.regs R.stop →
    ∃ t, Classified r s t

structure Expanded (trie : TrieAPI) (prior : List Decl) (line n : Cells) (p : Logic)
    (gs : List Cells) (s t : St) : Prop where
  run : Run B.uses_start s B.next t
  live : trie.Live (⟨n,line,.logic p⟩ :: prior) t
  out : t.regs R.out = s.regs R.out + (p.payload gs).length + 1
  payload : At t.mem (s.regs R.out) (p.payload gs ++ [0])
  mode : t.regs R.mode = s.regs R.mode
  stop : t.regs R.stop = s.regs R.stop
  names : t.regs R.names = s.regs R.names
  terms : t.regs R.terms = s.regs R.terms
  frame : ∀ a, a ≠ 5005 → (a < 3700000 ∨ 8500000 ≤ a) →
    (a < s.regs R.out ∨ s.regs R.out + (p.payload gs).length + 1 ≤ a) → t.mem a = s.mem a

structure LogicAPI (trie : TrieAPI) : Prop where
  run : ∀ {prior n p gs} {s : St} (line : Cells), trie.Marked prior n (s.regs R.name) s →
    3700000 ≤ s.regs R.name → s.regs R.name + 6 ≤ 8500000 →
    LogicSlice p s → s.regs R.stop ≤ 9286433 → Dependencies prior p.uses gs → fits p gs →
    (p.payload gs).length ≤ 262144 → 1048576 ≤ s.regs R.out →
    s.regs R.out + (p.payload gs).length + 1 ≤ 2097152 →
    ∃ t, Expanded trie prior line n p gs s t

end FormLang.Stage2.ModuleGuest
