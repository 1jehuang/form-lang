import FormLang.Stage2.SimdGuestDecisionTables
import FormLang.Stage2.SimdGuestBounds
import FormLang.Stage2.SimdGuestRecordRun

/-!
# Partial reservations and pending rows

The first pass sees five moving counts. `Walk` is the data needed by a
structural decision on those counts. `Live` records the bounds derived
from the prefix already consumed, not any validity of unread cells.
-/
namespace FormLang.Stage2.SimdGuest.Decision

structure Walk where
  mem : Memory
  plan : Nat
  src : Nat
  rv : Nat
  row : Nat
  pc : Nat

def Walk.out (u : Walk) := 9000000 + 4 * u.row

def start (m : Memory) : Walk :=
  ⟨setupRAM (clear m), 8500003, (layout m).image, (layout m).body, 0, 0⟩

structure Live (l : Layout) (u : Walk) : Prop where
  bounds : Bounds l
  src : u.src ≤ l.body
  remaining : l.body + 4 * u.pc ≤ u.src + 65536
  compact : u.row ≤ u.pc
  body : l.body ≤ u.rv
  initial : u.pc = 0 → u.plan = 8500003 ∧ u.mem 8500004 = l.n
  tables : Tables u.mem
  status : Clear u.mem

structure Matches (l : Layout) (u : Walk) (s : St) : Prop extends Fixed l s where
  mem : s.mem = u.mem
  plan : s.regs R.plan = u.plan
  src : s.regs R.src = u.src
  rv : s.regs R.rv = u.rv
  row : s.regs R.row = u.row
  pc : s.regs R.pc = u.pc
  out : s.regs R.out = u.out

variable {l : Layout} {u : Walk} {s t : St}

theorem start_live {m : Memory} (h : header m = none) : Live (layout m) (start m) := by
  have b := bounds h
  exact ⟨b, b.start, b.room, Nat.le_refl 0, Nat.le_refl _,
    fun _ => ⟨rfl, setup_low (clear m) (by decide : 8500004 < 8950000)⟩, setup_tables _,
    (cleared m).frame (fun a ha => setup_low _ (by omega))⟩

private theorem cursors (h : Fixed l s) (plan : s.regs R.plan = 8500003) :
    ∃ t, Run B.cursors s B.record t ∧ Matches l ⟨s.mem, 8500003, l.image, l.body, 0, 0⟩ t := by
  let t := setReg (setReg (setReg (setReg (setReg s R.src (s.regs R.image)) R.rv
    (s.regs R.body)) R.out 9000000) R.row 0) R.pc 0
  exact ⟨t, .assign (.assign (.assign (.assign (.assign (.label .refl))))),
    ⟨h.image, h.body, h.stop, h.table, h.groups⟩, rfl, plan, h.image, h.body, rfl, rfl, rfl⟩

theorem start_path (s : St) (h : header s.mem = none) :
    ∃ t, Run B.entry s B.record t ∧ Matches (layout s.mem) (start s.mem) t := by
  have init := header_path s
  rw [h] at init
  obtain ⟨v, path, mem, fixed, plan⟩ := init
  obtain ⟨w, setup, ram, keep⟩ := setup_path v
  have fixed' : Fixed (layout s.mem) w := by
    constructor
    all_goals rw [keep _ (by decide) (by decide) (by decide) (by decide)]
    · exact fixed.image
    · exact fixed.body
    · exact fixed.stop
    · exact fixed.table
    · exact fixed.groups
  have plan' : w.regs R.plan = 8500003 :=
    (keep _ (by decide) (by decide) (by decide) (by decide)).trans plan
  obtain ⟨t, enter, match'⟩ := cursors fixed' plan'
  rw [ram, mem] at match'
  exact ⟨t, path.trans (setup.trans enter), match'⟩

theorem Live.count (h : Live l u) : u.pc ≤ 16384 := by
  have := h.src
  have := h.remaining
  omega

def Walk.mark (u : Walk) : Walk :=
  {u with mem := Isa.upd u.mem (8900000 + u.pc) (u.row + 1)}

theorem Live.mark (h : Live l u) : Live l u.mark := by
  refine ⟨h.bounds, h.src, h.remaining, h.compact, h.body, ?_, ?_, ?_⟩
  · intro zero
    obtain ⟨plan, n⟩ := h.initial zero
    exact ⟨plan, (ite_eq_right (by omega : 8500004 ≠ 8900000 + u.pc)).trans n⟩
  · have := h.count
    exact h.tables.frame fun a lo _ => ite_eq_right (by omega : a ≠ 8900000 + u.pc)
  · exact h.status.frame fun a lo => ite_eq_right (by omega : a ≠ 8900000 + u.pc)

theorem Matches.mark (h : Matches l u s) : Matches l u.mark (Record.mark s) := by
  refine ⟨⟨h.image, h.body, h.stop, h.table, h.groups⟩, ?_, h.plan, h.src, h.rv, h.row, h.pc, h.out⟩
  simp only [Walk.mark, Record.mark, store, h.mem, h.row, h.pc]

theorem Matches.load (h : Matches l u s) : Matches l u (Record.load s) :=
  ⟨⟨h.image, h.body, h.stop, h.table, h.groups⟩, h.mem, h.plan, h.src, h.rv, h.row, h.pc, h.out⟩

structure Quad where
  op : Nat
  d : Nat
  a : Nat
  b : Nat

def fetch (m : Memory) (a : Nat) : Quad := ⟨m a, m (a+1), m (a+2), m (a+3)⟩

def Quad.put (q : Quad) (m : Memory) (a : Nat) : Memory :=
  Isa.upd (Isa.upd (Isa.upd (Isa.upd m a q.op) (a+1) q.d) (a+2) q.a) (a+3) q.b

theorem Quad.below (q : Quad) (m : Memory) {a b : Nat} (lo : a < b) : q.put m b a = m a := by
  simp only [Quad.put, Isa.upd]
  repeat rw [ite_eq_right (by omega)]

structure Holds (q : Quad) (s : St) : Prop where
  op : s.regs R.op = q.op
  d : s.regs R.d = q.d
  a : s.regs R.a = q.a
  b : s.regs R.b = q.b

theorem Matches.fetched (h : Matches l u s) : Holds (fetch u.mem u.src) (Record.load s) := by
  rw [← h.mem, ← h.src]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Extra old rows are consumed only for a multiword vector reservation.
Scalar native widths are independent of this number. -/
structure Piece where
  mem : Memory
  extra : Nat
  width : Nat
  planCells : Nat
  pending : Quad

variable {part : Piece}

def Walk.resume (u : Walk) (part : Piece) : Walk :=
  ⟨part.pending.put part.mem u.out, u.plan + part.planCells, u.src + 4*part.extra + 4,
    u.rv + part.width, u.row + 1, u.pc + part.extra + 1⟩

/-- Local obligations of the two subpaths from dispatch up to `emit`. -/
structure Prepared (l : Layout) (u : Walk) (part : Piece) (s : St) : Prop extends Fixed l s where
  mem : s.mem = part.mem
  plan : s.regs R.plan = u.plan + part.planCells
  src : s.regs R.src = u.src + 4 * part.extra
  pc : s.regs R.pc = u.pc + part.extra
  rv : s.regs R.rv = u.rv + part.width
  row : s.regs R.row = u.row
  out : s.regs R.out = u.out
  values : Holds part.pending s
  room : u.src + 4 * part.extra + 4 ≤ l.body
  tables : Tables part.mem
  status : Clear part.mem

theorem Prepared.live (p : Prepared l u part s) (h : Live l u) : Live l (u.resume part) := by
  refine ⟨h.bounds, p.room, ?_, ?_, Nat.le_trans h.body (Nat.le_add_right _ _), ?_, ?_, ?_⟩
  · have := h.remaining
    simp only [Walk.resume]; omega
  · have := h.compact
    simp only [Walk.resume]; omega
  · intro zero
    exact False.elim (Nat.succ_ne_zero (u.pc + part.extra) zero)
  · exact p.tables.frame fun a _ hi => part.pending.below part.mem
      (show a < u.out by unfold Walk.out; omega)
  · exact p.status.frame fun a hi => part.pending.below part.mem
      (show a < u.out by unfold Walk.out; omega)

theorem Prepared.emit (p : Prepared l u part s) : Matches l (u.resume part) (Record.emit s) := by
  refine ⟨⟨p.image, p.body, p.stop, p.table, p.groups⟩, ?_, p.plan,
    congrArg (· + 4) p.src, p.rv, congrArg (· + 1) p.row, congrArg (· + 1) p.pc, ?_⟩
  · change _ = part.pending.put part.mem u.out
    rw [← p.mem, ← p.out]
    simp only [Record.emit, setReg, store, Quad.put, p.values.op, p.values.d, p.values.a, p.values.b]
  · change s.regs R.out + 4 = 9000000 + 4 * (u.row + 1)
    rw [p.out, Walk.out]; omega

/-- Success still has to pass all later rows, alignment, branch and copy
checks. Failure has reached `halt` without publishing either segment. -/
def PiecePath (p : Cursor) (s : St) (l : Layout) (u : Walk) : Except Failure Piece → Prop
  | .error why => Completes p s (.refused why)
  | .ok part => ∃ t, Run p s B.emit t ∧ Prepared l u part t

theorem PiecePath.pre {p q : Cursor} {out : Except Failure Piece} (head : Run p s q t)
    (tail : PiecePath q t l u out) : PiecePath p s l u out := by
  cases out with
  | error => exact Completes.pre head tail
  | ok => obtain ⟨v, run, h⟩ := tail; exact ⟨v, head.trans run, h⟩

end FormLang.Stage2.SimdGuest.Decision
