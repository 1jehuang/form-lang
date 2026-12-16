import FormLang.Stage2.TermGuestRun
import FormLang.Stage2.TermHeapFrame

/-!
# Cut points of the term checker

These local obligations start at the actual instructions, with no execution
or verdict in the preconditions. An oversized scalar must be exhibited at
an actual reachable state. It is impossible under reachable ISA safety.
-/
namespace FormLang.Stage2.TermGuest
open TermMemo TermHeap

structure Loaded (s : St) (w : World) : Prop where
  mem : s.mem = w.mem
  heap : s.regs R.heap = addr w.len
  slots : s.regs R.slots = min w.len 25000

structure Saved (s t : St) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  stop : t.regs R.endPC = s.regs R.endPC
  sp : t.regs R.sp = s.regs R.sp
  floor : t.regs R.floor = s.regs R.floor
  ctx : t.regs R.ctx = s.regs R.ctx
  globals : t.regs R.globals = s.regs R.globals
  k : t.regs R.k = s.regs R.k

structure CallSaved (s t : St) : Prop extends Saved s t where
  op : t.regs R.op = s.regs R.op
  arg : t.regs R.arg = s.regs R.arg

def atJob : Job → Cursor
  | .intern _ => B.intern
  | .rewrite _ => B.rewrite

def Arguments (s : St) : Job → Prop
  | .intern tr => s.regs R.tag = tr.tag ∧ s.regs R.a = tr.a ∧ s.regs R.b = tr.b
  | .rewrite x => s.regs R.node = x.node ∧ s.regs R.sub = x.sub ∧
      s.regs R.cut = x.cut ∧ s.regs R.lift = x.lift

def Rejected (p : Cursor) (s : St) :=
  ∃ t, Run p s B.reject t ∧ t.regs R.globals = s.regs R.globals

def Overflow (p : Cursor) (s : St) := ∃ q t i, Run p s q t ∧ 2^64 ≤ t.regs i

def Completed (s : St) (w : World) (j : Job) :=
  ∃ t u r c, Run (atJob j) s B.result t ∧ Loaded t u ∧ CallSaved s t ∧
    t.regs R.node = r ∧ t.regs R.fuel + c = s.regs R.fuel ∧ Call (s.regs R.k) w j u r c

/-- Non-beta interning can complete or fail. Beta reduction instead enters
`rewrite`, with the actual lift register and the charge already taken. -/
def InternerCut : Prop := ∀ {s : St} {w : World} {tr : Triple} {d : Nat},
  Loaded s w → Ready w d → Admissible w.len (.intern tr) → Arguments s (.intern tr) →
  s.regs R.op ≠ 9 → Rejected B.intern s ∨ Completed s w (.intern tr) ∨
    ∃ t x, Run B.intern s B.rewrite t ∧ Loaded t w ∧ CallSaved s t ∧
      t.regs R.fuel + 1 = s.regs R.fuel ∧ Arguments t (.rewrite x) ∧
      route w.mem (s.regs R.lift) (.intern tr) = .tail (.rewrite x)

/-- A returning call stops before `result` pops its continuation word. -/
def CallCut : Prop := ∀ {s : St} {w : World} {j : Job} {d : Nat},
  Loaded s w → Ready w d → Admissible w.len j → Arguments s j → s.regs R.op ≠ 9 →
  1600000 ≤ s.regs R.k → s.regs R.k ≤ 2500100 →
  Rejected (atJob j) s ∨ Overflow (atJob j) s ∨ Completed s w j

/-- Stop before clearing the memo. `collect` includes the cold clear. -/
def SweepCut : Prop := ∀ {s : St} {w : World} {ds : List TermKernel.Decl} {d : Nat},
  Loaded s w → Layout w ⟨ds,[],[]⟩ d → 0 < ds.length → s.regs R.globals = ds.length →
  Rejected B.sweep s ∨ ∃ o t,
    TermCompact.collect w.mem w.len ds.length (s.regs R.fuel) = some o ∧
    Run B.sweep s B.cold t ∧ Saved s t ∧ cold t.mem = o.mem ∧
    t.regs R.heap = o.heap ∧ t.regs R.slots = o.slots ∧ t.regs R.fuel = o.fuel

end FormLang.Stage2.TermGuest
