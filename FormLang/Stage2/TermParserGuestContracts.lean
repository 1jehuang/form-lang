import FormLang.Stage2.TermParserGuestRun
import FormLang.Stage2.ProofDriverMemory

/-!
# Interfaces inside `parse.form`

Names are whole source spellings, while the guest uses node pointers. Each
line has its own spacing state. Only meaningful token arguments are constrained:
the operand left behind by a keyword, for example, is not consulted. Quoted
cells live in snapshots disjoint from both the tokens and the output.
-/
namespace FormLang.Stage2.TermParserGuest
open TermSource TermQuote SelfHost SelfHost.Stage1

abbrev Mem := Nat → Nat

structure Table where
  addr : Bytes → Nat
  valid : Bytes → Prop
  bounds : ∀ {n}, valid n → 4700004 ≤ addr n ∧ addr n + 3 < 8000000
  inj : ∀ {n m}, valid n → valid m → addr n = addr m → n = m

def Extends (a b : Table) : Prop := ∀ {n}, a.valid n → b.valid n ∧ b.addr n = a.addr n

theorem Extends.refl {a : Table} : Extends a a := fun h => ⟨h,rfl⟩

theorem Extends.trans {a b c : Table} (l : Extends a b) (r : Extends b c) : Extends a c := by
  intro n h
  obtain ⟨k,eq⟩ := l h
  exact ⟨(r k).1,(r k).2.trans eq⟩

def tagCode : Tag → Nat
  | .ident _ => 1
  | .sort _ => 2
  | .reflect _ => 12
  | .decl k => k.opcode
  | .binder k => closeOp k
  | .byKw => 9
  | .termKw => 11
  | .lpar => 40
  | .rpar => 41
  | .comma => 44
  | .colon => 58
  | .assign => 61
  | .arrow => 45
  | .maps => 62

def Arg (a : Table) (t : Tag) (v : Nat) : Prop :=
  match t with
  | .ident n => a.valid n ∧ v = a.addr n
  | .sort u | .reflect u => v = u
  | _ => True

inductive Wire (a : Table) : Tape → Bytes → Prop where
  | nil : Wire a [] []
  | cons {t gap v ts ws} : Arg a t v → Wire a ts ws →
      Wire a (⟨t,gap⟩ :: ts) (tagCode t :: v :: gap.toNat :: ws)

/-- The guest emits a complete triple even for the last NUL. -/
inductive Lexed (a : Table) (quotes : Nat → Prop) : List Bytes → Bytes → Prop where
  | nil : Lexed a quotes [] []
  | cons {line ls ts ws rest} {gap : Bool} :
      Tokens false line ts → Wire a ts ws →
      (∀ i b, ⟨.reflect i,b⟩ ∈ ts → quotes i) → Lexed a quotes ls rest →
      Lexed a quotes (line :: ls) (ws ++ [if ls.isEmpty then 0 else 10,0,gap.toNat] ++ rest)

def base (i : Nat) : Nat := if i = 0 then 8000000 else if i = 1 then 8600000 else 8800000

structure Copied (mem : Mem) (snap : Snapshot) (i : Nat) : Prop where
  ready : Ready snap i
  count : mem (4999-i) = (fields snap i).length
  data : At mem (base i) (fields snap i)

theorem Copied.frame {mem mem' : Mem} {snap i} (h : Copied mem snap i)
    (same : ∀ k, (4997 ≤ k ∧ k ≤ 4999) ∨ 8000000 ≤ k → mem' k = mem k) :
    Copied mem' snap i := by
  have := h.ready.1
  have lo : 8000000 ≤ base i := by unfold base; split <;> first | decide | split <;> decide
  exact ⟨h.ready,(same _ (.inl (by omega))).trans h.count,
    At_frame h.data fun k le _ => same k (.inr (Nat.le_trans lo le))⟩

structure GrammarStart (s : St) (m : TermKernel.Mode) (snap : Snapshot) (text : Bytes) : Prop where
  span : text ≠ [] ∧ text.length ≤ textLimit m ∧ 0 ∉ text
  status : s.mem 524286 ≠ 0
  budget : s.regs R.budget = m.limit
  globals : s.regs R.globals = 0
  tok : s.regs R.tok = 2300000
  stack : s.regs R.stack = 10000
  scope : s.regs R.scope = 20000
  out : s.regs R.out = 1048577
  n : s.regs R.n = 0
  peak : s.regs R.peak = 0
  tokens : ∃ (a : Table) (quotes : Nat → Prop) (ws : Bytes),
    Lexed a quotes (text.splitOn 10) ws ∧ At s.mem 2300000 ws ∧
    2300000 + ws.length ≤ 4700000 ∧ (∀ {n}, a.valid n → s.mem (a.addr n+3) = 0) ∧
    ∀ i, quotes i → Copied s.mem snap i

/-- The bit scratch area uses at most 64 consecutive cells. The length
and immutable snapshots, application state, and all earlier output survive. -/
structure Reflected (s t : St) (snap : Snapshot) (i : Nat) (ws : Bytes) : Prop where
  expanded : expand snap i = some ws
  data : At t.mem (s.regs R.out) ws
  budget : t.regs R.budget = s.regs R.budget
  globals : t.regs R.globals = s.regs R.globals
  decl : t.regs R.decl = s.regs R.decl
  name : t.regs R.name = s.regs R.name
  stack : t.regs R.stack = s.regs R.stack
  scope : t.regs R.scope = s.regs R.scope
  peak : t.regs R.peak = s.regs R.peak
  app : t.regs R.app = s.regs R.app
  tok : t.regs R.tok = s.regs R.tok + 3
  tmp : t.regs R.tmp = 0
  n : t.regs R.n = s.regs R.n + ws.length / 2
  bound : t.regs R.n ≤ s.regs R.budget
  out : t.regs R.out = s.regs R.out + ws.length
  frame : ∀ k, k ≠ 4996 → (k < 5000 ∨ 5064 ≤ k) →
    (k < s.regs R.out ∨ t.regs R.out ≤ k) → t.mem k = s.mem k

/-- The grammar consumes this cut only at the actual `reflect` branch.
In particular the budget, and even availability of an expansion, are
*conclusions* of a successful return, not assumptions on the term. -/
def Reflect : Prop := ∀ {s u : St} {snap i},
  Success B.reflect s u → s.mem 524286 ≠ 0 →
  s.regs R.budget ≤ 524288 → s.regs R.out = 1048577 + 2*s.regs R.n →
  s.mem (s.regs R.tok + 1) = i → Copied s.mem snap i →
  ∃ t ws, Success B.after_atom t u ∧ Reflected s t snap i ws

end FormLang.Stage2.TermParserGuest
