import FormLang.KernelLevelRows

/-!
# Native universe immediates and interning

The level pool has its own address space and is not swept by the term GC.
Model it as the ordered list of complete 80-word tables below `[9915]`.
The scalar operations below keep the fast paths from `bootstrap/term.form`.
They abstract fuel, the variable cache and individual RAM loads and stores.
-/
namespace FormLang.KernelLevel

open Stage2.TermKernel

abbrev Pool := List Table

def address (i : Nat) := 16760144 + 80 * i

theorem new_guard (i : Nat) : address i ≤ 16777136 ↔ i < 213 := by
  unfold address
  omega

structure Valid (pool : Pool) : Prop where
  unique : pool.Nodup
  cap : pool.length ≤ 213

theorem valid_empty : Valid [] := ⟨by simp, by decide⟩

structure Grows (pool next : Pool) : Prop where
  ok : Valid next
  kept : pool <+: next

variable {P Q R : Pool} {p a b : Nat} {x y : Expr}

theorem Valid.refl (ok : Valid P) : Grows P P := ⟨ok, List.prefix_refl P⟩

theorem Grows.trans (h : Grows P Q) (k : Grows Q R) : Grows P R :=
  ⟨k.ok, h.kept.trans k.kept⟩

/-- All symbolic results, unlike all immediate results, have a live arm
on the all-positive row. This is what prevents two encodings of constants. -/
def Table.Live (u : Table) := ∃ i, (u.row 15).arm i ≠ 0

theorem Table.not_live_lit {n : Nat} : ¬ (Table.lit n).Live := by simp [Live, lit, Row.lit]

theorem Table.live_param (i : Param) : (Table.param i).Live := by
  have top : ∀ j : Param, bit 15 j = 1 := by decide
  exact ⟨i, by simp [param, Row.param, top]⟩

theorem Table.Live.lift {u : Table} (h : u.Live) : u.lift.Live := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simp [Table.lift, Row.lift, hi]⟩

theorem Table.live_join {u v : Table} (op : Join) (nz : (v.row 15).base ≠ 0)
    (live : u.Live ∨ v.Live) : (Table.join op u v).Live := by
  rcases live with ⟨i, hi⟩ | ⟨i, hi⟩ <;> refine ⟨i, ?_⟩ <;>
    simp [join, Row.join, nz] <;> omega

/-- A scalar level held in a sort node, context, cache or level stack. -/
inductive Ref (pool : Pool) (p : Nat) (x : Expr) : Prop where
  | imm (small : p < 16760144) (form : x.norm = .lit p)
  | ptr (i : Nat) (addr : p = address i) (slot : pool[i]? = some x.norm) (live : x.norm.Live)

/-- Reading an immediate expands it to constant rows with all arms zero. -/
def read (pool : Pool) (p : Nat) : Option Table :=
  if p < 16760144 then some (.lit p) else pool[(p - 16760144) / 80]?

namespace Ref

theorem read_eq (h : Ref P p x) : read P p = some x.norm := by
  cases h with
  | imm lt eq => simp [read, lt, eq]
  | ptr i eq slot _ =>
    have large : ¬ p < 16760144 := by rw [eq, address]; omega
    rw [read, ite_eq_right large, eq, address, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (by decide : 0 < 80), slot]

theorem keep (h : Ref P p x) (k : Grows P Q) : Ref Q p x := by
  cases h with
  | imm lt eq => exact .imm lt eq
  | ptr i eq slot live =>
    obtain ⟨suffix, rfl⟩ := k.kept
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp slot
    exact .ptr i eq (by rw [List.getElem?_append_left lt, slot]) live

theorem congr (h : Ref P p x) (eq : ∀ ρ, x.eval ρ = y.eval ρ) : Ref P p y := by
  have same := Expr.norm_eq_iff.mpr eq
  cases h with
  | imm lt form => exact .imm lt (same.symm.trans form)
  | ptr i addr slot live => exact .ptr i addr (same ▸ slot) (same ▸ live)

theorem eval_imm (h : Ref P p x) (small : p < 16760144) (ρ : Env) : x.eval ρ = p := by
  have form := h.read_eq
  rw [read, ite_eq_left small] at form
  exact (Expr.norm_eq_iff (x := x) (y := .lit p)).mp (Option.some.inj form.symm) ρ

theorem imm_of_eval (small : p < 16760144) (h : ∀ ρ, x.eval ρ = p) : Ref P p x :=
  .imm small ((Expr.norm_eq_iff (y := .lit p)).mpr h)

theorem live (h : Ref P p x) (large : ¬ p < 16760144) : x.norm.Live := by
  cases h with
  | imm lt _ => contradiction
  | ptr _ _ _ present => exact present

theorem nonzero (h : Ref P p x) (nz : p ≠ 0) : (x.norm.row 15).base ≠ 0 := by
  cases h with
  | imm _ form => rw [form]; exact nz
  | ptr _ _ _ present =>
    obtain ⟨i, hi⟩ := present
    exact fun hz => hi (Nat.eq_zero_of_le_zero (hz ▸ (x.spec 15 (fun _ => 0)).tight i))

/-- The forward direction needs neither a sorted pool nor a uniqueness premise. -/
theorem sound (left : Ref P a x) (right : Ref P a y) : ∀ ρ, x.eval ρ = y.eval ρ :=
  Expr.norm_eq_iff.mp (Option.some.inj (left.read_eq.symm.trans right.read_eq))

/-- Exact native comparison for any two represented levels in the same pool,
including references kept from earlier successful operations. -/
theorem eq_iff (ok : Valid P) (left : Ref P a x) (right : Ref P b y) :
    a = b ↔ ∀ ρ, x.eval ρ = y.eval ρ := by
  constructor
  · rintro rfl
    exact left.sound right
  · intro eq
    have right' := right.congr (fun ρ => (eq ρ).symm)
    cases left with
    | imm _ form =>
      cases right' with
      | imm _ form' => exact congrArg (fun u => (u.row 0).base) (form.symm.trans form')
      | ptr _ _ _ live => exact False.elim (Table.not_live_lit (form ▸ live))
    | ptr i addr slot live =>
      cases right' with
      | imm _ form => exact False.elim (Table.not_live_lit (form ▸ live))
      | ptr j addr' slot' _ =>
        obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp slot
        have ij : i = j := (ok.unique.getElem?_inj lt).mp (slot.trans slot'.symm)
        rw [addr, addr', ij]

/-- Exactly the zero guard used for theorem commits and proof-domain tags. -/
theorem zero_iff (ok : Valid P) (h : Ref P p x) : p = 0 ↔ ∀ ρ, x.eval ρ = 0 :=
  eq_iff ok h (x := x) (y := .lit 0) (.imm (by decide) rfl)

end Ref

/-- `level_lookup`/`level_equal`, with the allocation guard only on misses.
`Table` equality tests the 80 offsets, not a hash or a valuation oracle. -/
def intern (pool : Pool) (u : Table) : Option (Pool × Nat) :=
  let i := pool.idxOf u
  if i < pool.length then some (pool, address i)
  else if address pool.length ≤ 16777136 then some (pool ++ [u], address pool.length)
  else none

theorem intern_spec (ok : Valid P) (live : x.norm.Live)
    (run : intern P x.norm = some (Q, p)) : Grows P Q ∧ Ref Q p x := by
  unfold intern at run
  dsimp only at run
  split at run
  · next lt =>
      cases run
      exact ⟨ok.refl, .ptr _ rfl (by rw [List.getElem?_eq_getElem lt, List.getElem_idxOf]) live⟩
  · next miss =>
      split at run
      · next guard =>
          cases run
          have fresh : x.norm ∉ P := fun mem => miss (List.idxOf_lt_length_iff.mpr mem)
          have unique : (P ++ [x.norm]).Nodup := by
            refine List.nodup_append.mpr ⟨ok.unique, by simp, ?_⟩
            intro u hu v hv
            obtain rfl := List.mem_singleton.mp hv
            exact fun h => fresh (h ▸ hu)
          have cap : (P ++ [x.norm]).length ≤ 213 := by
            rw [List.length_append, List.length_singleton]
            exact (new_guard P.length).mp guard
          exact ⟨⟨⟨unique, cap⟩, List.prefix_append _ _⟩, .ptr _ rfl (by simp) live⟩
      · contradiction

/-- A valid hit in `[9911+i]` gives exactly the result of re-running the
intern search, including when no new table would fit. -/
theorem cached_param (ok : Valid P) {i : Param} (cached : Ref P p (.param i)) :
    intern P (.param i) = some (P, p) := by
  cases cached with
  | imm _ form =>
    have live : (Expr.param i).norm.Live := Table.live_param i
    exact False.elim (Table.not_live_lit (form ▸ live))
  | ptr j addr slot _ =>
    obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp slot
    have idx := ok.unique.idxOf_getElem j lt
    rw [hit] at idx
    change P.idxOf (Table.param i) = j at idx
    simp [intern, idx, lt, addr]

/-- Both `level_succ` (12) and formation of the enclosing Sort (15). -/
def increment (pool : Pool) (p : Nat) : Option (Pool × Nat) :=
  if p < 16760144 then some (pool, p + 1)
  else do
    let u ← read pool p
    intern pool u.lift

theorem increment_spec (ok : Valid P) (h : Ref P a x)
    (fits : (x.norm.row 15).base + 1 < 16760144)
    (run : increment P a = some (Q, p)) : Grows P Q ∧ Ref Q p (.succ x) := by
  unfold increment at run
  split at run
  · next small =>
      cases run
      have form := h.read_eq
      rw [read, ite_eq_left small] at form
      rw [← Option.some.inj form] at fits
      exact ⟨ok.refl, Ref.imm_of_eval fits (fun ρ => congrArg Nat.succ (h.eval_imm small ρ))⟩
  · next large =>
      rw [h.read_eq] at run
      exact intern_spec ok (h.live large).lift run

/-- `level_join`, including zero, identical-scalar and two-immediate returns.
For Pi (`op = 4`) the early return for immediate arguments in `close` has
the same cases as `.imax` here. -/
def combine (pool : Pool) (op : Join) (a b : Nat) : Option (Pool × Nat) :=
  if b = 0 then some (pool, if op = .max then a else b)
  else if a = 0 ∨ a = b then some (pool, b)
  else if a < 16760144 ∧ b < 16760144 then some (pool, max a b)
  else do
    let u ← read pool a
    let v ← read pool b
    intern pool (.join op u v)

private theorem same_right (op : Join) (u v : Nat) (h : u = 0 ∨ u = v) :
    v = op.eval u v := by
  cases op <;> rcases h with rfl | rfl <;> simp [Join.eval, piLevel] <;> split <;> simp_all

theorem combine_spec (ok : Valid P) (left : Ref P a x) (right : Ref P b y) {op : Join}
    (run : combine P op a b = some (Q, p)) : Grows P Q ∧ Ref Q p (.join op x y) := by
  unfold combine at run
  split at run
  · next zero =>
      cases run
      have hy := (right.zero_iff ok).mp zero
      refine ⟨ok.refl, ?_⟩
      cases op with
      | max => exact left.congr (by intro ρ; simp [Expr.eval, Join.eval, hy])
      | imax => exact right.congr (by intro ρ; simp [Expr.eval, Join.eval, piLevel, hy])
  · next nz =>
      split at run
      · next same =>
          cases run
          refine ⟨ok.refl, right.congr (fun ρ => same_right op _ _ ?_)⟩
          exact same.imp (fun h => (left.zero_iff ok).mp h ρ)
            (fun h => (Ref.eq_iff ok left right).mp h ρ)
      · split at run
        · next small =>
            cases run
            refine ⟨ok.refl, Ref.imm_of_eval (by omega) ?_⟩
            intro ρ
            rw [Expr.eval, left.eval_imm small.1, right.eval_imm small.2]
            cases op <;> simp [Join.eval, piLevel, nz]
        · next symbolic =>
            rw [left.read_eq, right.read_eq] at run
            have live : x.norm.Live ∨ y.norm.Live := by
              by_cases small : a < 16760144
              · exact .inr (right.live (fun lt => symbolic ⟨small, lt⟩))
              · exact .inl (left.live small)
            exact intern_spec ok (Table.live_join op (right.nonzero nz) live) run

/-- The type pointer of a checked term denotes `Sort p`, interpreting the
level field in the frame's shared pool and parameter assignment. -/
def Sorted (pool : Pool) (p : Nat) (ρ : Env) (Γ : List Term) (t : Term) : Prop :=
  ∃ x, Ref pool p x ∧ Typing Γ t (.sort (x.eval ρ))

variable {ρ : Env} {Γ : List Term} {A B : Term}

theorem Sorted.typing (h : Sorted P p ρ Γ A) (r : Ref P p x) :
    Typing Γ A (.sort (x.eval ρ)) := by
  obtain ⟨y, ry, typed⟩ := h
  rw [r.sound ry ρ]
  exact typed

theorem Sorted.prop (h : Sorted P 0 ρ Γ A) : Typing Γ A (.sort 0) :=
  h.typing (x := .lit 0) (.imm (by decide) rfl)

/-- The sort computed on the Pi path, for any common assignment to the
frame's parameters. The body is checked in the extended context. -/
theorem pi_formation (ok : Valid P) (dom : Sorted P a ρ Γ A) (body : Sorted P b ρ (A :: Γ) B)
    (run : combine P .imax a b = some (Q, p)) : Grows P Q ∧ Sorted Q p ρ Γ (.pi A B) := by
  obtain ⟨x, left, ha⟩ := dom
  obtain ⟨y, right, hb⟩ := body
  obtain ⟨growth, result⟩ := combine_spec ok left right run
  exact ⟨growth, .join .imax x y, result, Typing.pi ha hb⟩

end FormLang.KernelLevel
