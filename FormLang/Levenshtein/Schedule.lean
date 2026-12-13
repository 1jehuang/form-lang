import FormLang.Levenshtein.Distance
import FormLang.Levenshtein.Oracle

/-!
# Fresh all-pairs distance tables for nine words

A round takes any list of at most four upper-triangle pairs. It emits one
keyed distance per query, in order. These are algorithmic costs, not SIMD
instructions or cycles. Even unrestricted `Prog` guards inspecting the words
cannot emit rows. Unlike the opaque oracle's minimax argument, the pointwise
lower bound here uses the requirement to materialize a fresh table.
-/
namespace FormLang.Levenshtein.Schedule
open MyersOracle

inductive Resource where
  | queries
  | rounds

structure State where
  input : Input
  output : List (Edge × Nat)

structure Round where
  pairs : List Edge
  capacity : pairs.length ≤ 4
  legal : ∀ e ∈ pairs, valid 9 e

def counts (q r : Nat) : Cost Resource :=
  ⟨fun | .queries => q | .rounds => r⟩

/-- The algorithm executes the certified rolling-row code, not the recursive spec. -/
def row (x : Input) (e : Edge) := (e, runDistance (x e.1) (x e.2))

theorem row_eq (x : Input) (e : Edge) : row x e = (e, score x e) := by
  simp only [row, score, runDistance_eq]

abbrev iface : Iface Resource where
  St := State
  Op := Round
  step b s := ({ s with output := s.output ++ b.pairs.map (row s.input) },
               counts b.pairs.length 1)

/-- Only the new suffix counts as the table. Its graph must be exactly the
36 required bindings. Order and repeated identical bindings are immaterial. -/
def spec (s t : State) : Prop :=
  t.input = s.input ∧ ∃ fresh, t.output = s.output ++ fresh ∧
    ∀ e d, (e, d) ∈ fresh ↔ valid 9 e ∧ d = score s.input e

def exactCost (_ : State) := counts 36 9

private theorem window_valid (s l : Nat) (hl : l < 4) : valid 9 (windowEdge s l) := by
  rw [lane_correspondence s l hl]
  unfold edge
  split <;> simp only [valid] <;> omega

/-- One text and its four cyclic predecessor patterns, in physical lane order. -/
def window (s : Nat) : Round where
  pairs := (List.range 4).map (windowEdge s)
  capacity := by simp
  legal := by
    intro e h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    exact window_valid s l (List.mem_range.mp hl)

def windows := (List.range 9).map window

def issue : List Round → Prog Round State
  | [] => .skip
  | b :: bs => .seq (.op b) (issue bs)

def body := issue windows

theorem post_issue (bs : List Round) (s : State) :
    post iface (issue bs) s =
      { s with output := s.output ++ (bs.flatMap Round.pairs).map (row s.input) } := by
  induction bs generalizing s with
  | nil => simp [issue, post, exec]
  | cons b bs ih =>
    rw [issue, post_seq, ih]
    simp [post, exec, iface, List.append_assoc]

theorem cost_issue (bs : List Round) (s : State) :
    cost iface (issue bs) s = counts (bs.flatMap Round.pairs).length bs.length := by
  induction bs generalizing s with
  | nil => apply Cost.ext; funext r; cases r <;> rfl
  | cons b bs ih =>
    rw [issue, cost_seq, ih]
    apply Cost.ext
    funext r
    cases r <;> simp [cost, exec, iface, counts, Nat.add_comm]

theorem issue_correct (bs : List Round)
    (covers : ∀ e, valid 9 e → e ∈ bs.flatMap Round.pairs) :
    Meets iface spec (issue bs) := by
  intro s
  rw [post_issue]
  refine ⟨rfl, _, rfl, ?_⟩
  intro e d
  rw [List.mem_map]
  constructor
  · rintro ⟨f, hf, eq⟩
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hf
    rw [row_eq] at eq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨b.legal f hb, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨e, covers e he, row_eq _ _⟩

theorem body_correct : Meets iface spec body := by
  apply issue_correct
  intro e he
  obtain ⟨g, hg, t, ht, l, hl, eq⟩ := window_cover e he
  refine List.mem_flatMap.mpr ⟨window (3*g+t), ?_, ?_⟩
  · exact List.mem_map.mpr ⟨3*g+t, List.mem_range.mpr (by omega), rfl⟩
  · exact List.mem_map.mpr ⟨l, List.mem_range.mpr hl, eq⟩

theorem body_cost (s : State) : cost iface body s = exactCost s := by
  rw [body, cost_issue]
  rfl

/-- A run emits exactly one row per query and at most four per round. -/
structure Accounts (s t : State) (c : Cost Resource) : Prop where
  rows : t.output.length = s.output.length + c.get .queries
  width : c.get .queries ≤ 4 * c.get .rounds

private theorem Accounts.trans {s t u : State} {a b : Cost Resource}
    (ha : Accounts s t a) (hb : Accounts t u b) : Accounts s u (a + b) := by
  constructor
  · rw [hb.rows, ha.rows, Nat.add_assoc, Cost.add_get]
  · rw [Cost.add_get, Cost.add_get, Nat.mul_add]
    exact Nat.add_le_add ha.width hb.width

theorem accounting (p : Prog Round State) (s : State) :
    Accounts s (post iface p s) (cost iface p s) := by
  induction p generalizing s with
  | op b => exact ⟨by simp [post, cost, exec, iface, counts], b.capacity⟩
  | skip => exact ⟨rfl, Nat.le_refl _⟩
  | seq _ _ ih jh => exact (ih s).trans (jh _)
  | ite c _ _ ih jh =>
    simp only [post, cost, exec]
    split
    · exact ih s
    · exact jh s
  | rep n p ih =>
    induction n generalizing s with
    | zero => exact ⟨rfl, Nat.le_refl _⟩
    | succ n jh => exact (ih s).trans (jh _)

/-- In particular the cyclic implementation emits exactly 36 fresh rows. -/
theorem materializes (s : State) :
    ∃ fresh, (post iface body s).output = s.output ++ fresh ∧ fresh.length = 36 ∧
      ∀ e d, (e, d) ∈ fresh ↔ valid 9 e ∧ d = score s.input e := by
  obtain ⟨_, fresh, out, graph⟩ := body_correct s
  refine ⟨fresh, out, ?_, graph⟩
  have rows := (accounting body s).rows
  rw [out, List.length_append, body_cost] at rows
  exact Nat.add_left_cancel rows

/-- Distinct keys in the fresh suffix force the lower bound even if guards
know the full input, the old table already suffices, or all answers coincide. -/
theorem lower_bound : LowerBound iface spec exactCost := by
  intro p hp s
  obtain ⟨_, fresh, out, graph⟩ := hp s
  have size : (triangle 9).length ≤ (fresh.map Prod.fst).length := by
    apply (distinct_edges 9).length_le_of_subset
    intro e he
    exact List.mem_map.mpr ⟨(e, score s.input e),
      (graph e _).mpr ⟨(mem_triangle 9 e).mp he, rfl⟩, rfl⟩
  rw [List.length_map] at size
  obtain ⟨rows, width⟩ := accounting p s
  rw [out, List.length_append] at rows
  have edges := twice_size 9
  intro r
  cases r <;> simp only [exactCost, counts] <;> omega

/-- A competing schedule can even repeat all queries: it meets the very
same specification but spends twice as much on both resources. -/
theorem duplicate_schedule :
    Meets iface spec (.seq body body) ∧
    ∀ s, cost iface (.seq body body) s = counts 72 18 := by
  constructor
  · intro s
    obtain ⟨hx, a, ha, ga⟩ := body_correct s
    obtain ⟨hy, b, hb, gb⟩ := body_correct (post iface body s)
    rw [post_seq]
    refine ⟨hy.trans hx, a ++ b, ?_, ?_⟩
    · rw [hb, ha, List.append_assoc]
    · intro e d
      rw [List.mem_append, ga, gb, hx, or_self]
  · intro s
    rw [cost_seq, body_cost, body_cost]
    apply Cost.ext
    funext r
    cases r <;> rfl

/-- Pointwise full optimality for fresh materialization at this interface. -/
def schedule : Fn iface .full where
  body := body
  spec := spec
  costFn := exactCost
  lowerBound := exactCost
  spec_ok := body_correct
  cost_exact := body_cost
  lb_valid := lower_bound
  certificate := fun _ _ => rfl

/-- Executable public entry point with no implicit padding of missing words. -/
def runNine (words : Fin 9 → List UInt8) : List (Edge × Nat) :=
  let x := fun i => if h : i < 9 then words ⟨i,h⟩ else []
  (post iface schedule.body ⟨x,[]⟩).output

theorem runNine_spec (words : Fin 9 → List UInt8) :
    (runNine words).length = 36 ∧ ∀ i j : Fin 9, i < j → ∀ d,
      ((i.val,j.val),d) ∈ runNine words ↔ d = MyersUnary.distance (words i) (words j) := by
  let x := fun i => if h : i < 9 then words ⟨i,h⟩ else []
  obtain ⟨fresh, hout, len, graph⟩ := materializes ⟨x,[]⟩
  have hrun : runNine words = fresh := hout
  rw [hrun]
  refine ⟨len, ?_⟩
  intro i j lt d
  rw [graph]
  have hv : valid 9 (i.val, j.val) := ⟨lt, j.isLt⟩
  simp [hv, score, x, i.isLt, j.isLt]

end FormLang.Levenshtein.Schedule
