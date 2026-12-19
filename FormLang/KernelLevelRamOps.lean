import FormLang.KernelLevelRamIntern

/-!
# Two clients of the RAM interner

`successor` models `level_succ`, including the invocation by `level_sort`.
It builds the temporary from individual loads of `cut+q`. `parameter`
models the variable-cache read and conditional store at `level_answer`.
The parameter mask generator is still summarized by `Table.param`: we
materialize its final words, not the instructions doubling the period or
the intermediate zero stores. Neither operation models `level_keep`.
-/
namespace FormLang.KernelLevel.Ram

/-- In addition to the pool invariant, a nonempty cache slot refers to the
right parameter. An empty slot does not imply absence from the pool. -/
structure Ready (m : Mem) (P : Pool) : Prop where
  rep : Rep m P
  valid : Valid P
  cache : ∀ i : Param, load m (9911+i.val) ≠ 0 → Ref P (load m (9911+i.val)) (.param i)

variable {m r : Mem} {P Q : Pool} {p k fuel : Nat} {u : Table} {x : Expr} {i : Param}

def boot (m : Mem) : Mem := store (fill m 9911 (fun _ _ => 0) 4) 9915 16760144

theorem boot_ready (wide : Fits m) : Ready (boot m) [] := by
  have clear (i : Param) : load (fill m 9911 (fun _ _ => 0) 4) (9911+i.val) = 0 :=
    fill_inside i.isLt
  refine ⟨init ?_, valid_empty, ?_⟩
  · intro a
    by_cases away : a < 9911 ∨ 9911+4 ≤ a
    · rw [fill_outside away]
      exact wide a
    · let j : Param := ⟨a-9911, by omega⟩
      have eq : a = 9911+j.val := by dsimp [j]; omega
      rw [eq, clear]
      decide
  · intro j
    rw [boot, load_store, ite_eq_right (by omega), clear]
    simp

theorem Ready.after (h : Ready m P) (post : Post m r P Q u p) (grow : Grows P Q) :
    Ready r Q := by
  refine ⟨post.rep, grow.ok, ?_⟩
  intro j
  rw [post.frame _ (by omega) (.inl (by unfold address; omega))]
  exact fun nz => (h.cache j nz).keep grow

/-- Replacing the temporary does not disturb any live pool or cache word. -/
private theorem Ready.filled (h : Ready m P) {f : Mem → Nat → Nat}
    (block : Block (fill m 16760064 f 80) 16760064 u) (fits : ∀ q, u.word q < 2^64) :
    Ready (fill m 16760064 f 80) P := by
  refine ⟨⟨?_, h.rep.cap, ?_, ?_⟩, h.valid, ?_⟩
  · intro a
    by_cases away : a < 16760064 ∨ 16760064+80 ≤ a
    · rw [fill_outside away]
      exact h.rep.fits a
    · let q : Fin 80 := ⟨a-16760064, by omega⟩
      have eq : a = 16760064+q.val := by dsimp [q]; omega
      rw [eq, block]
      exact fits _
  · rw [fill_outside (.inl (by decide)), h.rep.cursor]
  · intro j v slot q
    rw [fill_outside (.inr (by unfold address; omega))]
    exact h.rep.entry j v slot q
  · intro j
    rw [fill_outside (.inl (by omega))]
    exact h.cache j

/-- `level_lift_row` and `level_lift_arm` flattened in their original order.
Increment every base, including zero, but do not create absent arms. -/
def lift (m : Mem) (p : Nat) : Mem :=
  fill m 16760064 (fun r q =>
    let v := load r (p+q)
    if q % 5 = 0 ∨ v ≠ 0 then v+1 else 0) 80

theorem lift_block (ptr : 16760144 ≤ p) (src : Block m p u) :
    Block (lift m p) 16760064 u.lift := by
  intro q
  rw [lift, fill_inside q.isLt]
  dsimp only
  rw [fill_outside (.inr (by omega)), src q]
  by_cases base : q.val % 5 = 0
  · simp [Table.word, base, Table.lift, Row.lift]
  · simp [Table.word, base, Table.lift, Row.lift, Ne, ite_not]

private theorem source (rep : Rep m P) (ref : Ref P p x) (ptr : 16760144 ≤ p) :
    Block m p x.norm ∧ p+80 ≤ load m 9915 := by
  cases ref with
  | imm small _ => omega
  | ptr j eq slot _ =>
    have lt := (List.getElem?_eq_some_iff.mp slot).choose
    rw [eq, rep.cursor]
    exact ⟨rep.entry j _ slot, by unfold address; omega⟩

/-- Per-word bounds at the actual symbolic `level_succ` input. No semantic
assignment to a variable is restricted by this coefficient bound. -/
theorem lift_read (rep : Rep m P) (ref : Ref P p x) (bound : Bounded x 285)
    (ptr : 16760144 ≤ p) (q : Fin 80) :
    16760064+q.val < p ∧ p+q.val < load m 9915 ∧ load m 9915 < 16777216 ∧
    load m (p+q.val) ≤ 285 ∧ load (lift m p) (16760064+q.val) ≤ 286 := by
  obtain ⟨src, seen⟩ := source rep ref ptr
  have := rep.bounds
  rw [src q, lift_block ptr src q]
  exact ⟨by omega, by omega, by omega, bound.word q, bound.succ.word q⟩

private theorem lifted (h : Ready m P) (ref : Ref P p x) (bound : Bounded x 285)
    (ptr : 16760144 ≤ p) : Ready (lift m p) P ∧ Block (lift m p) 16760064 x.norm.lift := by
  have block := lift_block ptr (source h.rep ref ptr).1
  exact ⟨h.filled block (fun q => Nat.lt_of_le_of_lt (bound.succ.word q) (by decide)), block⟩

def successor (m : Mem) (p fuel : Nat) : Mem × Option Nat :=
  if p < 16760144 then (m, some (p+1)) else execute (lift m p) fuel

/-- One equation gives the converse too: the only extra failure is lack of
fuel for a symbolic lookup. On that failure the temporary was already built. -/
theorem successor_eq (h : Ready m P) (ref : Ref P p x) (bound : Bounded x 285) (fuel : Nat) :
    successor m p fuel =
      if p < 16760144 then expand m P (increment P p)
      else if required (lift m p) ≤ fuel then expand (lift m p) P (increment P p)
      else (lift m p, none) := by
  unfold successor increment
  split
  · simp [expand, realize]
  · next large =>
    obtain ⟨start, tmp⟩ := lifted h ref bound (Nat.le_of_not_gt large)
    rw [ref.read_eq, execute_eq start.rep tmp]
    rfl

theorem successor_sound (h : Ready m P) (ref : Ref P p x) (bound : Bounded x 285)
    (ran : successor m p fuel = (r, some k)) :
    ∃ Q, increment P p = some (Q, k) ∧ Ready r Q ∧ Grows P Q ∧ Ref Q k (.succ x) := by
  unfold successor at ran
  split at ran
  · next small =>
    cases ran
    have call : increment P p = some (P, p+1) := by simp [increment, small]
    have fits : (x.norm.row 15).base + 1 < 16760144 := by have := bound 15; omega
    exact ⟨P, call, h, increment_spec h.valid ref fits call⟩
  · next large =>
    obtain ⟨start, tmp⟩ := lifted h ref bound (Nat.le_of_not_gt large)
    obtain ⟨Q, call, post⟩ := execute_post start.rep tmp ran
    obtain ⟨grow, result⟩ := intern_spec (x := .succ x) h.valid (ref.live large).lift call
    refine ⟨Q, ?_, start.after post grow, grow, result⟩
    rw [increment, ite_eq_right large, ref.read_eq]
    exact call

private theorem repeat_increment {wire : Wire} (ok : Valid P) (out : Emitted P wire p k x) :
    increment P p = some (P, k) := by
  by_cases small : p < 16760144
  · have call : increment P p = some (P, p+1) := by simp [increment, small]
    have fits : (x.norm.row 15).base + 1 < 16760144 := by have := out.bound 15; omega
    have ref := (increment_spec ok out.term fits call).2
    rw [call, (Ref.eq_iff ok ref out.inferred).mpr (fun _ => rfl)]
  · rw [increment, ite_eq_right small, out.term.read_eq]
    change intern P (Expr.succ x).norm = some (P, k)
    cases out.inferred with
    | imm _ form =>
      have live : (Expr.succ x).norm.Live := (out.term.live small).lift
      exact False.elim (Table.not_live_lit (form ▸ live))
    | ptr j addr slot _ =>
      obtain ⟨lt, hit⟩ := List.getElem?_eq_some_iff.mp slot
      have idx := ok.unique.idxOf_getElem j lt
      rw [hit] at idx
      simp [intern, idx, lt, addr]

/-- Replay `level_sort` on the output pool of an actual successful `run`.
Even a full pool must return the inferred field again. At most the temporary
is rewritten. This does not presume any RAM simulation of the segment body. -/
theorem replay_sort {origin : Pool} {wire : Wire} (ok : Valid origin)
    (ran : run origin wire = some (P, p, k)) (h : Ready m P) (enough : 17120 ≤ fuel) :
    successor m p fuel = ((if p < 16760144 then m else lift m p), some k) := by
  obtain ⟨_, x, out⟩ := run_sound ok ran
  rw [successor_eq h out.term out.bound, repeat_increment h.valid out]
  split
  · simp [expand, realize]
  · next large =>
    obtain ⟨start, tmp⟩ := lifted h out.term out.bound (Nat.le_of_not_gt large)
    have cost := required_bounds start.rep tmp
    rw [ite_eq_left (by omega)]
    simp [expand, realize]

/-- Materialize a completed table, e.g. at the exit of `level_mask`. -/
def prepare (m : Mem) (u : Table) : Mem :=
  fill m 16760064 (fun _ q => u.word ⟨q % 80, by omega⟩) 80

theorem prepared (m : Mem) (u : Table) : Block (prepare m u) 16760064 u := by
  intro q
  rw [prepare, fill_inside q.isLt]
  exact congrArg u.word (Fin.ext (Nat.mod_eq_of_lt q.isLt))

theorem Ready.prepare_table (h : Ready m P) (fits : ∀ q, u.word q < 2^64) :
    Ready (prepare m u) P := h.filled (prepared m u) fits

private theorem Ready.param (h : Ready m P) (i : Param) : Ready (prepare m (.param i)) P := by
  have bound : Bounded (.param i) 1 := by intro j; change bit j i ≤ 1; unfold bit; omega
  exact h.prepare_table fun q => Nat.lt_of_le_of_lt (bound.word q) (by decide)

/-- `level_answer` only writes the variable cache after a successful lookup. -/
def remember (i : Param) (out : Mem × Option Nat) : Mem × Option Nat :=
  match out.2 with
  | none => out
  | some p => (store out.1 (9911+i.val) p, some p)

def parameter (m : Mem) (i : Param) (fuel : Nat) : Mem × Option Nat :=
  let p := load m (9911+i.val)
  if p ≠ 0 then (m, some p)
  else remember i (execute (prepare m (.param i)) fuel)

/-- Hits bypass even the fixed 80-unit precharge. On misses the exact
interner cost applies and any failure leaves the cache untouched. -/
theorem parameter_eq (h : Ready m P) (i : Param) (fuel : Nat) :
    parameter m i fuel =
      if load m (9911+i.val) ≠ 0 then expand m P (intern P (.param i))
      else
        let start := prepare m (.param i)
        if required start ≤ fuel then remember i (expand start P (intern P (.param i)))
        else (start, none) := by
  unfold parameter
  dsimp only
  split
  · next hit => simp [cached_param h.valid (h.cache i hit), expand, realize]
  · rw [execute_eq (h.param i).rep (prepared m _)]
    split <;> rfl

private theorem Ready.save (h : Ready m P) (ref : Ref P p (.param i)) (small : p < 2^64) :
    Ready (store m (9911+i.val) p) P := by
  refine ⟨⟨h.rep.fits.store_word _ small, h.rep.cap, ?_, ?_⟩, h.valid, ?_⟩
  · rw [load_store, ite_eq_right (by omega), h.rep.cursor]
  · intro j v slot q
    rw [load_store, ite_eq_right (by unfold address; omega)]
    exact h.rep.entry j v slot q
  · intro j
    rw [load_store]
    split
    · next eq =>
      have same : j = i := Fin.ext (by omega)
      exact fun _ => same.symm ▸ ref
    · exact h.cache j

theorem parameter_sound (h : Ready m P) (ran : parameter m i fuel = (r, some p)) :
    ∃ Q, intern P (.param i) = some (Q, p) ∧ Ready r Q ∧ Grows P Q ∧
      Ref Q p (.param i) ∧ load r (9911+i.val) = p := by
  unfold parameter at ran
  dsimp only at ran
  split at ran
  · next hit =>
    cases ran
    have ref := h.cache i hit
    exact ⟨P, cached_param h.valid ref, h, h.valid.refl, ref, rfl⟩
  · cases call : execute (prepare m (.param i)) fuel with
    | mk s value =>
      rw [call] at ran
      cases value with
      | none => simp [remember] at ran
      | some _ =>
        cases ran
        have start := h.param i
        obtain ⟨Q, abs, post⟩ := execute_post start.rep (prepared m _) call
        obtain ⟨grow, ref⟩ := intern_spec (x := .param i) h.valid (Table.live_param i) abs
        have small : p < 2^64 := by have := post.bounds; omega
        exact ⟨Q, abs, (start.after post grow).save ref small, grow, ref, by simp [load_store]⟩

end FormLang.KernelLevel.Ram
