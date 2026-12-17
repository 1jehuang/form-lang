import FormLang.Stage2.SimdGuestFrame

/-!
# Slot 37 decisions on untrusted RAM

Counts are cells, not bytes. A declaration need not be row aligned, and
there is no declared length for the relocation table. All reads below are
from the actual entry RAM, not from a pre-parsed `Input` or a zero-padded
packet. The diagnostic identifies a failing stage, not another guest port.
-/
namespace FormLang.Stage2.SimdGuest.Decision
open SelfHost

abbrev Memory := Nat → Nat

inductive Failure where
  | shortPlan | longPlan | shortImage | longImage | shortPayload | longPayload
  | terminal | declaration | firstFence | firstWord | noGroups | tooManyGroups
  | relocation | exhausted | partialRow | scalar
  | missingPlan | badPlan | span | reservation
  | unusedPlan | noBody | unusedPayload | branch | wideWord
  deriving DecidableEq, Repr

/-- The two output segments consist of cells. The first is a flat list
of four-cell rows. There is no readback claim on rejection. -/
inductive Verdict where
  | refused (why : Failure)
  | accepted (isa payload : List Nat)
  deriving DecidableEq, Repr

def Clear (m : Memory) : Prop := m 524285 = 0 ∧ m 524286 = 0 ∧ m 524287 = 0

theorem Clear.frame {m m' : Memory} (h : Clear m) (eq : ∀ a ≤ 524287, m' a = m a) :
    Clear m' :=
  ⟨(eq _ (by decide)).trans h.1, (eq _ (by decide)).trans h.2.1,
   (eq _ (by decide)).trans h.2.2⟩

structure Posted (isa payload : List Nat) (m : Memory) : Prop where
  output : At m 9000000 (isa ++ payload)
  split : m 524285 = isa.length
  status : m 524286 = 0
  total : m 524287 = isa.length + payload.length
  image : 8 ≤ isa.length ∧ isa.length ≤ 65536 ∧ isa.length % 4 = 0
  size : 2 ≤ payload.length ∧ payload.length ≤ 241664
  words : ∀ w ∈ payload, w < 2^32

def Observed (m : Memory) : Verdict → Prop
  | .refused _ => Clear m
  | .accepted isa payload => Posted isa payload m

def Completes (p : Cursor) (s : St) (v : Verdict) : Prop :=
  ∃ t, Run p s B.halt t ∧ Observed t.mem v

theorem Completes.pre {p q : Cursor} {s t : St} {v : Verdict} (head : Run p s q t)
    (tail : Completes q t v) : Completes p s v := by
  obtain ⟨u, path, result⟩ := tail
  exact ⟨u, head.trans path, result⟩

/-- The inclusive last payload address is the ECALL, not the first table cell. -/
structure Layout where
  image : Nat
  body : Nat
  stop : Nat
  n : Nat

def Layout.table (l : Layout) := l.stop + 1

def layout (m : Memory) : Layout :=
  let image := 8500003 + m 8500000
  let body := image + m 8500001
  ⟨image, body, body + m 8500002 - 1, m 8500004⟩

structure Bounds (l : Layout) : Prop where
  low : 8500003 ≤ l.image
  start : l.image ≤ l.body
  room : l.body ≤ l.image + 65536
  live : l.body < l.stop
  high : l.stop < 8900000
  capacity : l.stop + 1 ≤ l.body + 241664
  groups : 0 < l.n ∧ l.n ≤ 16
  separate : l.table + 16384 < 8900000

structure Fixed (l : Layout) (s : St) : Prop where
  image : s.regs R.image = l.image
  body : s.regs R.body = l.body
  stop : s.regs R.end = l.stop
  table : s.regs R.table = l.table
  groups : s.regs R.n = l.n

/-- Each failed range test exits before the later counts or their data
are needed. In particular an absurdly large value is never a loop bound. -/
def counts (m : Memory) : Option Failure :=
  if m 8500000 < 4 then some .shortPlan else
  if m 8500000 > 65536 then some .longPlan else
  if m 8500001 < 4 then some .shortImage else
  if m 8500001 > 65536 then some .longImage else
  if m 8500002 < 2 then some .shortPayload else
  if m 8500002 > 241664 then some .longPayload else none

private theorem guard_ok {p : Prop} [Decidable p] {e : Failure} {tail : Option Failure} :
    (if p then some e else tail) = none ↔ ¬p ∧ tail = none := by split <;> simp [*]

theorem counts_ok {m : Memory} : counts m = none ↔
    4 ≤ m 8500000 ∧ m 8500000 ≤ 65536 ∧ 4 ≤ m 8500001 ∧ m 8500001 ≤ 65536 ∧
    2 ≤ m 8500002 ∧ m 8500002 ≤ 241664 := by
  simp [counts, guard_ok]

private def markers (m : Memory) (l : Layout) : Option Failure :=
  if m l.stop ≠ 115 then some .terminal else
  if m 8500003 ≠ 16 then some .declaration else
  if m l.image ≠ 5 then some .firstFence else
  if m l.body ≠ 301990003 then some .firstWord else none

private def groups (l : Layout) : Option Failure :=
  if l.n = 0 then some .noGroups else
  if l.n > 16 then some .tooManyGroups else none

private def first (e : Option Failure) (next : Unit → Option Failure) : Option Failure :=
  match e with | some why => some why | none => next ()

private theorem first_ok {e : Option Failure} {next : Unit → Option Failure} :
    first e next = none ↔ e = none ∧ next () = none := by cases e <;> simp [first]

def header (m : Memory) : Option Failure :=
  first (counts m) fun _ => first (markers m (layout m)) fun _ => groups (layout m)

theorem header_counts {m : Memory} {e : Failure} (h : counts m = some e) :
    header m = some e := by rw [header, h]; rfl

theorem header_ok {m : Memory} : header m = none ↔
    counts m = none ∧ m (layout m).stop = 115 ∧ m 8500003 = 16 ∧ m (layout m).image = 5 ∧
      m (layout m).body = 301990003 ∧ 0 < m 8500004 ∧ m 8500004 ≤ 16 := by
  simp only [header, first_ok, markers, groups, guard_ok]
  simp [layout, Nat.pos_iff_ne_zero, and_assoc]

theorem bounds {m : Memory} (good : header m = none) : Bounds (layout m) := by
  obtain ⟨valid, _, _, _, _, n⟩ := header_ok.mp good
  obtain ⟨_, plans, _, isa, lo, hi⟩ := counts_ok.mp valid
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.add_le_add_left isa _,
    by simp only [layout]; omega, by simp only [layout]; omega, by simp only [layout]; omega, n,
    by simp only [Layout.table, layout]; omega⟩

def clear (m : Memory) := Isa.upd (Isa.upd (Isa.upd m 524285 0) 524286 0) 524287 0

theorem cleared (m : Memory) : Clear (clear m) := ⟨rfl, rfl, rfl⟩

private def reset (s : St) := setReg {s with mem := clear s.mem} R.plan 8500003

private def proceed (p : Cursor) (e : Option Failure) :=
  match e with | none => p | some _ => B.halt

private theorem count_path (s : St) :
    Run B.entry s (proceed B.pointers (counts s.mem)) (reset s) := by
  refine .store (.store (.store (.assign ?_)))
  unfold counts
  iterate 6
    split
    · rename_i h; exact .yes (l := .halt) (decide_eq_true h) .refl
    rename_i h; refine .no (decide_eq_false h) ?_
  exact .refl

private def pointers (s : St) (l : Layout) :=
  setReg (setReg (setReg (setReg s R.image l.image) R.body l.body) R.end l.stop) R.table l.table

private theorem pointer_path (s : St) :
    Run B.pointers (reset s) B.markers (pointers (reset s) (layout s.mem)) :=
  .assign (.assign (.assign (.assign .refl)))

private theorem marker_path (s : St) :
    let u := pointers (reset s) (layout s.mem)
    Run B.markers u (proceed (B.markers.drop 4) (markers s.mem (layout s.mem))) u := by
  dsimp only
  have clean (a : Nat) (h : 524287 < a) : clear s.mem a = s.mem a := by
    simp only [clear, Isa.upd]
    repeat rw [ite_eq_right (by omega)]
  have stop : 524287 < (layout s.mem).stop := by simp only [layout]; omega
  have first : 524287 < (layout s.mem).image := by simp only [layout]; omega
  have body : 524287 < (layout s.mem).body := by simp only [layout]; omega
  unfold markers
  rw [← clean _ stop, ← clean _ first, ← clean _ body]
  iterate 4
    split
    · rename_i h; exact .yes (l := .halt) (decide_eq_true h) .refl
    rename_i h; refine .no (decide_eq_false h) ?_
  exact .refl

private theorem group_path (s : St) :
    let l := layout s.mem
    let u := pointers (reset s) l
    Run (B.markers.drop 4) u (proceed B.setup (groups l))
      (setReg u R.n l.n) := by
  dsimp only
  refine .assign ?_
  unfold groups
  iterate 2
    split
    · rename_i h; exact .yes (l := .halt) (decide_eq_true h) .refl
    rename_i h; refine .no (decide_eq_false h) ?_
  exact .refl

/-- All three status cells are cleared even on the first failing guard.
The success case fixes only the pointers and group count used by setup. -/
theorem header_path (s : St) :
    match header s.mem with
    | some e => Completes B.entry s (.refused e)
    | none => ∃ t, Run B.entry s B.setup t ∧ t.mem = clear s.mem ∧
        Fixed (layout s.mem) t ∧ t.regs R.plan = 8500003 := by
  have count := count_path s
  rw [header]
  cases h : counts s.mem with
  | some e => rw [h] at count; exact ⟨_, count, cleared s.mem⟩
  | none =>
    rw [h] at count
    have pointer := count.trans (pointer_path s)
    have marker := marker_path s
    simp only [first]
    cases hm : markers s.mem (layout s.mem) with
    | some e => rw [hm] at marker; exact ⟨_, pointer.trans marker, cleared s.mem⟩
    | none =>
      rw [hm] at marker
      have group := group_path s
      dsimp only at group ⊢
      cases hg : groups (layout s.mem) with
      | some e => rw [hg] at group; exact ⟨_, pointer.trans (marker.trans group), cleared s.mem⟩
      | none =>
        rw [hg] at group
        exact ⟨_, pointer.trans (marker.trans group), rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- A resource refusal does not assume the rest of the packet even exists. -/
theorem resource_refusal {s : St} {e : Failure} (bad : counts s.mem = some e) :
    ∃ t, Run B.entry s B.halt t ∧ Clear t.mem := by
  have path := count_path s
  rw [bad] at path
  exact ⟨_, path, cleared s.mem⟩

end FormLang.Stage2.SimdGuest.Decision
