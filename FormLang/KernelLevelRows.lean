import FormLang.Stage2.TermRules

/-!
# Exact conversion for native symbolic universe levels

`bootstrap/term.form` makes one 5-word row for each zero/positive pattern
of its four parameters. This file models the contents of the 80 words at
`level_intern`, not a test of the level at 16 sample points. The semantic
specification uses the existing declarative kernel's `piLevel`.
-/
namespace FormLang.KernelLevel

open Stage2.TermKernel

abbrev Param := Fin 4
abbrev Mask := Fin 16
abbrev Env := Param → Nat

/-- `level_period` doubles 1 `i` times. `level_mask` writes alternating
blocks of that length, starting at 0. -/
def bit (m : Mask) (i : Param) : Nat := m.val / 2 ^ i.val % 2

/-- On a fixed row, positive variables are 1 plus arbitrary offsets. -/
def assign (m : Mask) (t : Env) : Env := fun i => if bit m i = 0 then 0 else t i + 1

private theorem pack {a : Nat} (small : a ≤ 1) (b : Nat) :
    (a + 2 * b) / 2 = b ∧ (a + 2 * b) % 2 = a := by omega

private theorem mask_exists (b : Env) (small : ∀ i, b i ≤ 1) : ∃ m, ∀ i, bit m i = b i := by
  have h₀ := small 0
  have h₁ := small 1
  have h₂ := small 2
  have h₃ := small 3
  let hi := b 2 + 2 * b 3
  let mid := b 1 + 2 * hi
  refine ⟨⟨b 0 + 2 * mid, by unfold mid hi; omega⟩, ?_⟩
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, bit, Fin.val_succ,
    Fin.val_zero, Nat.pow_succ, Nat.pow_zero, ← Nat.div_div_eq_div_mul, Nat.div_one]
  rw [(pack h₀ mid).1, (pack h₁ hi).1, (pack h₂ (b 3)).1]
  exact ⟨(pack h₀ mid).2, (pack h₁ hi).2, (pack h₂ (b 3)).2, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h₃)⟩

theorem assign_surjective (ρ : Env) : ∃ m t, assign m t = ρ := by
  obtain ⟨m, hm⟩ := mask_exists (fun i => if ρ i = 0 then 0 else 1) (by intro i; split <;> decide)
  refine ⟨m, fun i => ρ i - 1, ?_⟩
  funext i
  simp only [assign, hm]
  by_cases h : ρ i = 0
  · simp [h]
  · simp [h, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

/-- Both the explicit operation 14 and the Pi return path 4 use `imax`. -/
inductive Join where
  | max | imax
  deriving DecidableEq

def Join.eval : Join → Nat → Nat → Nat
  | .max => Nat.max
  | .imax => piLevel

structure Row where
  base : Nat
  arm : Env

namespace Row

def lit (n : Nat) : Row := ⟨n, fun _ => 0⟩

def param (m : Mask) (i : Param) : Row :=
  ⟨bit m i, fun j => if j = i then bit m i else 0⟩

/-- `level_lift_row` and `level_lift_arm`: a zero arm stays absent. -/
def lift (r : Row) : Row :=
  ⟨r.base + 1, fun i => if r.arm i = 0 then 0 else r.arm i + 1⟩

/-- `level_join_row`: test the *right base*, not the whole table, before
`level_max` or `level_zero`. Missing arms compare as zero. -/
def join (op : Join) (r s : Row) : Row :=
  if op = .imax ∧ s.base = 0 then lit 0
  else ⟨max r.base s.base, fun i => max (r.arm i) (s.arm i)⟩

/-- Characterize the maximum by its upper bounds. `tight` is essential:
the base is the exact value at offset zero, not just another lower bound. -/
structure Spec (r : Row) (t : Env) (n : Nat) : Prop where
  tight : ∀ i, r.arm i ≤ r.base
  bounds : ∀ d, n ≤ d ↔ r.base ≤ d ∧ ∀ i, r.arm i ≠ 0 → r.arm i + t i ≤ d

variable {r s : Row} {t : Env} {n k : Nat}

theorem spec_lit (t : Env) (n : Nat) : (lit n).Spec t n := by
  constructor <;> simp [lit]

theorem spec_param (m : Mask) (t : Env) (i : Param) :
    (param m i).Spec t (assign m t i) := by
  constructor
  · intro j
    simp only [param]
    split <;> omega
  · intro d
    simp only [param, assign]
    rcases Nat.mod_two_eq_zero_or_one (m.val / 2 ^ i.val) with h | h
    · change bit m i = 0 at h
      simp [h]
    · change bit m i = 1 at h
      rw [h, ite_eq_right Nat.one_ne_zero]
      constructor
      · intro le
        refine ⟨by omega, ?_⟩
        intro j
        split
        · next eq => subst j; omega
        · simp
      · rintro ⟨_, ha⟩
        have := ha i (by simp)
        simp only [ite_true] at this
        omega

theorem Spec.base_le (h : r.Spec t n) : r.base ≤ n := (h.bounds n).mp (Nat.le_refl n) |>.1

theorem Spec.zero_iff (h : r.Spec t n) : n = 0 ↔ r.base = 0 := by
  constructor
  · intro hn
    exact Nat.eq_zero_of_le_zero (hn ▸ h.base_le)
  · intro hb
    apply Nat.eq_zero_of_le_zero
    refine (h.bounds 0).mpr ⟨Nat.le_of_eq hb, ?_⟩
    intro i hi
    have := h.tight i
    omega

theorem Spec.lift (h : r.Spec t n) : r.lift.Spec t (n + 1) := by
  constructor
  · intro i
    simp only [Row.lift]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (h.tight i)
  · intro d
    cases d with
    | zero => simp [Row.lift]
    | succ d =>
      simp only [Row.lift, Nat.succ_le_succ_iff, h.bounds]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro i
      by_cases hz : r.arm i = 0 <;> simp [hz, Nat.succ_add]

private theorem max_arm (a b x d : Nat) :
    (max a b ≠ 0 → max a b + x ≤ d) ↔ (a ≠ 0 → a + x ≤ d) ∧ (b ≠ 0 → b + x ≤ d) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  have hm : max a b ≠ 0 := fun h => ha (Nat.eq_zero_of_le_zero (h ▸ Nat.le_max_left _ _))
  simp [ha, hb, hm, ← Nat.add_max_add_right, Nat.max_le]

private theorem spec_max (a : r.Spec t n) (b : s.Spec t k) :
    Spec ⟨max r.base s.base, fun i => max (r.arm i) (s.arm i)⟩ t (max n k) := by
  constructor
  · intro i
    exact Nat.max_le.mpr ⟨Nat.le_trans (a.tight i) (Nat.le_max_left _ _),
      Nat.le_trans (b.tight i) (Nat.le_max_right _ _)⟩
  · intro d
    simp only [Nat.max_le, a.bounds, b.bounds, max_arm]
    constructor
    · exact fun ⟨⟨hr, ha⟩, hs, hb⟩ => ⟨⟨hr, hs⟩, fun i => ⟨ha i, hb i⟩⟩
    · exact fun ⟨⟨hr, hs⟩, h⟩ => ⟨⟨hr, fun i => (h i).1⟩, hs, fun i => (h i).2⟩

theorem Spec.join (op : Join) (a : r.Spec t n) (b : s.Spec t k) :
    (Row.join op r s).Spec t (op.eval n k) := by
  cases op with
  | max => exact spec_max a b
  | imax =>
    simp only [Row.join, Join.eval, piLevel, true_and, b.zero_iff]
    split
    · exact spec_lit t 0
    · exact spec_max a b

theorem Spec.unique (a : r.Spec t n) (b : r.Spec t k) : n = k := by
  have eq (d) := (a.bounds d).trans (b.bounds d).symm
  exact Nat.le_antisymm ((eq k).mpr (Nat.le_refl _)) ((eq n).mp (Nat.le_refl _))

/-- Recover one coefficient by increasing only its parameter. Taking the
other base as the offset suffices even when that row lacks the arm. -/
private theorem recover_arm {f : Env → Nat} (a : ∀ t, r.Spec t (f t))
    (b : ∀ t, s.Spec t (f t)) (i : Param) : r.arm i ≤ s.arm i := by
  by_cases missing : r.arm i = 0
  · exact missing ▸ Nat.zero_le _
  let t : Env := fun j => if j = i then s.base else 0
  have le : f t ≤ s.arm i + s.base := by
    refine ((b t).bounds _).mpr ⟨Nat.le_add_left _ _, ?_⟩
    intro j _
    have := (b t).tight j
    by_cases h : j = i
    · simp [t, h]
    · simp only [t, ite_eq_right h]; omega
  have bound := (((a t).bounds _).mp le).2 i missing
  simpa [t] using bound

theorem recover_base {f : Env → Nat} (a : ∀ t, r.Spec t (f t)) :
    r.base = f (fun _ => 0) := by
  have h := a (fun _ => 0)
  exact Nat.le_antisymm h.base_le ((h.bounds _).mpr ⟨Nat.le_refl _, fun i _ => h.tight i⟩)

theorem ext (base : r.base = s.base) (arms : ∀ i, r.arm i = s.arm i) : r = s := by
  cases r; cases s
  exact congr (congrArg Row.mk base) (funext arms)

theorem recover {f : Env → Nat} (a : ∀ t, r.Spec t (f t)) (b : ∀ t, s.Spec t (f t)) :
    r = s :=
  ext ((recover_base a).trans (recover_base b).symm)
    (fun i => Nat.le_antisymm (recover_arm a b i) (recover_arm b a i))

end Row

structure Table where
  row : Mask → Row

namespace Table

def lit (n : Nat) : Table := ⟨fun _ => Row.lit n⟩
def param (i : Param) : Table := ⟨fun m => Row.param m i⟩
def lift (u : Table) : Table := ⟨fun m => (u.row m).lift⟩
def join (op : Join) (u v : Table) : Table := ⟨fun m => Row.join op (u.row m) (v.row m)⟩

/-- Offset `q` in `level_equal`, `level_copy` and the temporary at 16760064. -/
def word (u : Table) (q : Fin 80) : Nat :=
  let r := u.row ⟨q.val / 5, by omega⟩
  if h : q.val % 5 = 0 then r.base else r.arm ⟨q.val % 5 - 1, by omega⟩

theorem word_base (u : Table) (m : Mask) :
    u.word ⟨5 * m.val, by omega⟩ = (u.row m).base := by
  simp only [word, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide : 0 < 5),
    Fin.eta, dite_true]

theorem word_arm (u : Table) (m : Mask) (i : Param) :
    u.word ⟨5 * m.val + 1 + i.val, by omega⟩ = (u.row m).arm i := by
  unfold word
  dsimp only
  split
  · omega
  · have hm : (5 * m.val + 1 + i.val) / 5 = m.val := by omega
    have hi : (5 * m.val + 1 + i.val) % 5 - 1 = i.val := by omega
    exact congr (congrArg (fun k => (u.row k).arm) (Fin.ext hm)) (Fin.ext hi)

theorem ext {u v : Table} (h : ∀ m, u.row m = v.row m) : u = v := by
  cases u; cases v
  exact congrArg Table.mk (funext h)

theorem words_iff (u v : Table) : (∀ q, u.word q = v.word q) ↔ u = v := by
  constructor
  · intro h
    apply ext
    intro m
    apply Row.ext
    · rw [← word_base, ← word_base, h]
    · intro i
      rw [← word_arm, ← word_arm, h]
  · rintro rfl q
    rfl

/-- Use exactly the 80 native word comparisons for pool lookup. -/
instance : DecidableEq Table := fun u v => decidable_of_iff _ (words_iff u v)

end Table

/-- Logical levels, including those produced by sort and Pi formation. -/
inductive Expr where
  | lit (n : Nat)
  | param (i : Param)
  | succ (x : Expr)
  | join (op : Join) (x y : Expr)

namespace Expr

def eval : Expr → Env → Nat
  | .lit n, _ => n
  | .param i, ρ => ρ i
  | .succ x, ρ => x.eval ρ + 1
  | .join op x y, ρ => op.eval (x.eval ρ) (y.eval ρ)

def norm : Expr → Table
  | .lit n => .lit n
  | .param i => .param i
  | .succ x => x.norm.lift
  | .join op x y => .join op x.norm y.norm

theorem spec (x : Expr) (m : Mask) (t : Env) :
    (x.norm.row m).Spec t (x.eval (assign m t)) := by
  induction x with
  | lit n => exact Row.spec_lit _ _
  | param i => exact Row.spec_param _ _ _
  | succ _ ih => exact ih.lift
  | join op _ _ a b => exact Row.Spec.join op a b

theorem norm_eq_iff {x y : Expr} : x.norm = y.norm ↔ ∀ ρ, x.eval ρ = y.eval ρ := by
  constructor
  · intro h ρ
    obtain ⟨m, t, rfl⟩ := assign_surjective ρ
    exact (x.spec m t).unique (h.symm ▸ y.spec m t)
  · intro h
    apply Table.ext
    intro m
    apply Row.recover (x.spec m)
    intro t
    rw [h]
    exact y.spec m t

/-- Exactness, in both directions. No bound on parameter values, expression
depth or number of uses of `imax`. -/
theorem words_eq_iff (x y : Expr) :
    (∀ q, x.norm.word q = y.norm.word q) ↔ ∀ ρ, x.eval ρ = y.eval ρ :=
  (Table.words_iff _ _).trans norm_eq_iff

end Expr

end FormLang.KernelLevel
