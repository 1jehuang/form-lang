import FormLang.KernelLevelRamSearch

/-!
# From metered RAM search to `KernelLevel.intern`

The executable block ends at `level_answer`, before the optional cache
write. The model carries RAM even on failure. `required` is a specification
of the exact fuel threshold, not a second lookup performed by `execute`.
-/
namespace FormLang.KernelLevel.Ram

variable {m r : Mem} {P Q : Pool} {u : Table} {p q n d i fuel budget slots : Nat}

private theorem mismatch_again (first : mismatch m p 0 n = some d) (enough : d < budget) :
    mismatch m p 0 budget = some d := by
  obtain ⟨_, _, diff, before⟩ := mismatch_some first
  cases next : mismatch m p 0 budget with
  | none => exact False.elim (diff (mismatch_none.mp next d (by omega) (by omega)))
  | some j =>
    obtain ⟨_, _, other, prior⟩ := mismatch_some next
    have eq : j = d := Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => diff (prior d (by omega) h)))
      (Nat.le_of_not_gt (fun h => other (before j (by omega) h)))
    rw [eq]

/-- A completed search will follow precisely the same path with *any*
budget covering its actual comparisons. This permits shrinking the budget. -/
private theorem scan_again (done : (scan m p fuel slots).stop ≠ .spent)
    (enough : (scan m p fuel slots).charge ≤ budget) :
    (scan m p budget slots).stop = (scan m p fuel slots).stop ∧
    (scan m p budget slots).attempts = (scan m p fuel slots).attempts := by
  induction slots generalizing p fuel budget with
  | zero => simp [scan]
  | succ slots ih =>
    by_cases atEnd : p = load m 9915
    · simp [scan, atEnd]
    simp only [scan, ite_eq_right atEnd] at done enough ⊢
    cases cmp : mismatch m p 0 (min fuel 80) with
    | none =>
      simp only [cmp] at done enough ⊢
      have ge : 80 ≤ fuel := Nat.le_of_not_gt fun short => done (ite_eq_left short)
      simp [Search.charge, Nat.min_eq_right ge] at enough
      rw [Nat.min_eq_right ge] at cmp
      simp [Nat.min_eq_right enough, cmp, Nat.not_lt.mpr ge, Nat.not_lt.mpr enough,
        Nat.min_eq_right ge]
    | some d =>
      simp only [cmp] at done enough ⊢
      have cost : d+1 + (scan m (p+80) (fuel-(d+1)) slots).charge ≤ budget := by
        simpa [Search.charge, Search.record] using enough
      have lt := (mismatch_some cmp).2.1
      have more : d < min budget 80 := by omega
      rw [mismatch_again cmp more]
      have same := ih (budget := budget-(d+1)) done (by omega)
      simp only [Search.record, same.1, same.2, and_self]

/-- Maximum charge is 80 plus 213 times 80. Early differences often make
the actual threshold much smaller, and the last mismatch may use all fuel. -/
def required (m : Mem) : Nat := 80 + (lookup m 17120).charge

theorem required_bounds (rep : Rep m P) (tmp : Block m 16760064 u) :
    80 ≤ required m ∧ required m ≤ 80 + 80 * P.length ∧ 80 + 80 * P.length ≤ 17120 := by
  have cost := (lookup_spec rep tmp (by decide : 80 ≤ 17120)).cost
  have cap := rep.cap
  unfold required
  omega

private theorem lookup_again (done : (lookup m fuel).stop ≠ .spent)
    (enough : 80 + (lookup m fuel).charge ≤ budget) :
    (lookup m budget).stop = (lookup m fuel).stop ∧
    (lookup m budget).attempts = (lookup m fuel).attempts := by
  by_cases short : fuel < 80
  · simp [lookup, short] at done
  have pay : ¬ budget < 80 := by omega
  simp only [lookup, ite_eq_right short, ite_eq_right pay] at done enough ⊢
  exact scan_again done (by omega)

/-- Exact outcome at any budget, including zero. This is a statement about
*search*: `.fresh` may still fail the native capacity guard. -/
theorem lookup_stop (rep : Rep m P) (tmp : Block m 16760064 u) (fuel : Nat) :
    (lookup m fuel).stop = if required m ≤ fuel then target P u 0 else .spent := by
  have maxed := lookup_spec rep tmp (by decide : 80 ≤ 17120)
  have cap := rep.cap
  have full : (lookup m 17120).stop = target P u 0 := by
    rcases maxed.stop with eq | ⟨_, _, short⟩
    · exact eq
    · omega
  split
  · next enough =>
    have done : (lookup m 17120).stop ≠ .spent := by rw [full, target]; split <;> simp
    exact (lookup_again done enough).1.trans full
  · next short =>
    by_cases paid : 80 ≤ fuel
    · have checked := lookup_spec rep tmp paid
      rcases checked.stop with endAt | ⟨spent, _⟩
      · have done : (lookup m fuel).stop ≠ .spent := by rw [endAt, target]; split <;> simp
        have cost := checked.cost
        have again := lookup_again done (budget := 17120) (by omega)
        apply False.elim
        apply short
        unfold required Search.charge
        rw [again.2]
        have eq := checked.balance
        unfold Search.charge at eq
        omega
      · exact spent
    · simp [lookup, Nat.lt_of_not_le paid]

/-- No subtraction wraps: insufficient fuel for the precharge is untouched,
and after that the loop spends at most the available comparison budget. -/
theorem lookup_left (rep : Rep m P) (tmp : Block m 16760064 u) (fuel : Nat) :
    (lookup m fuel).left = if fuel < 80 then fuel else fuel - required m := by
  split
  · next short => simp [lookup, short]
  · next paid =>
    have checked := lookup_spec rep tmp (Nat.le_of_not_gt paid)
    by_cases enough : required m ≤ fuel
    · have bound := required_bounds rep tmp
      have done : (lookup m 17120).stop ≠ .spent := by
        rw [lookup_stop rep tmp, ite_eq_left (by omega), target]
        split <;> simp
      have again := lookup_again done enough
      have eq := checked.balance
      unfold Search.charge at eq
      rw [again.2] at eq
      unfold required Search.charge
      omega
    · rcases checked.stop with endAt | ⟨_, zero, _⟩
      · rw [lookup_stop rep tmp, ite_eq_right enough, target] at endAt
        split at endAt <;> contradiction
      · omega

/-- `level_new` tests the current pointer *only on misses*. A failed search
or allocation has no write effects before branching to `reject`. -/
def finish (m : Mem) : Stop → Mem × Option Nat
  | .hit p => (m, some p)
  | .fresh p => if p > 16777136 then (m, none) else (append m p, some p)
  | .spent | .badCursor => (m, none)

def execute (m : Mem) (fuel : Nat) : Mem × Option Nat := finish m (lookup m fuel).stop

/-- The only possible RAM changes on a successful abstract `intern`. -/
def realize (m : Mem) (P Q : Pool) : Mem :=
  if P.length < Q.length then append m (address P.length) else m

def expand (m : Mem) (P : Pool) : Option (Pool × Nat) → Mem × Option Nat
  | none => (m, none)
  | some (Q, p) => (realize m P Q, some p)

theorem execute_eq (rep : Rep m P) (tmp : Block m 16760064 u) (fuel : Nat) :
    execute m fuel = if required m ≤ fuel then expand m P (intern P u) else (m, none) := by
  rw [execute, lookup_stop rep tmp]
  split
  · unfold target intern
    dsimp only [Nat.zero_add]
    split
    · simp [finish, expand, realize]
    · by_cases room : address P.length ≤ 16777136
      · simp [finish, expand, realize, room, Nat.not_lt.mpr room]
      · simp [finish, expand, room, Nat.lt_of_not_le room]
  · rfl

/-- In either direction the returned pointer and the exact updated memory
are fixed. The abstract interner need not know about RAM or metering. -/
theorem execute_iff (rep : Rep m P) (tmp : Block m 16760064 u) :
    execute m fuel = (r, some p) ↔ required m ≤ fuel ∧
      ∃ Q, intern P u = some (Q, p) ∧ r = realize m P Q := by
  rw [execute_eq rep tmp]
  split
  · next enough =>
    cases intern P u with
    | none => simp [expand]
    | some out =>
      obtain ⟨Q, k⟩ := out
      simp [expand, enough, eq_comm (a := r), and_assoc]
      exact and_comm
  · next short => simp [short]

theorem execute_reject (rep : Rep m P) (tmp : Block m 16760064 u) :
    execute m fuel = (r, none) ↔ r = m ∧
      (fuel < required m ∨ (u ∉ P ∧ P.length = 213)) := by
  rw [execute_eq rep tmp]
  have cap := rep.cap
  split
  · next paid =>
    simp only [intern, List.idxOf_lt_length_iff, new_guard, Nat.not_lt.mpr paid, false_or]
    by_cases hit : u ∈ P
    · simp [expand, hit]
    · by_cases room : P.length < 213
      · simp [expand, hit, room, Nat.ne_of_lt room]
      · simp [expand, hit, Nat.le_antisymm cap (Nat.le_of_not_gt room), eq_comm]
  · next short => simp [Nat.lt_of_not_le short, eq_comm]

/-- The only possible changes are [9915] and the newly allocated span.
All former pool words, cache, temporary, stack and unrelated data survive. -/
structure Post (m r : Mem) (P Q : Pool) (u : Table) (p : Nat) : Prop where
  rep : Rep r Q
  kept : P <+: Q
  result : ∃ i, p = address i ∧ Q[i]? = some u
  frame : ∀ a, a ≠ 9915 → (a < address P.length ∨ address Q.length ≤ a) →
    load r a = load m a

theorem Post.block (post : Post m r P Q u p) : Block r p u := by
  obtain ⟨j, rfl, slot⟩ := post.result
  exact post.rep.entry j _ slot

theorem Post.bounds (post : Post m r P Q u p) :
    16760144 ≤ p ∧ p+80 ≤ load r 9915 ∧ load r 9915 ≤ 16777184 := by
  obtain ⟨j, rfl, slot⟩ := post.result
  have lt := (List.getElem?_eq_some_iff.mp slot).choose
  have cap := post.rep.cap
  rw [post.rep.cursor]
  unfold address
  omega

theorem realize_post (rep : Rep m P) (tmp : Block m 16760064 u)
    (call : intern P u = some (Q, p)) : Post m (realize m P Q) P Q u p := by
  unfold intern at call
  dsimp only at call
  split at call
  · next hit =>
    cases call
    rw [realize, ite_eq_right (Nat.lt_irrefl _)]
    exact ⟨rep, List.prefix_refl _, ⟨_, rfl, by rw [List.getElem?_eq_getElem hit,
      List.getElem_idxOf]⟩, fun _ _ _ => rfl⟩
  · split at call
    · next room =>
      cases call
      rw [realize, ite_eq_left (by simp)]
      refine ⟨rep.append_table ((new_guard _).mp room) tmp, List.prefix_append _ _,
        ⟨_, rfl, by simp⟩, ?_⟩
      intro a other outside
      rw [List.length_append, List.length_singleton, ← address_step] at outside
      exact append_outside other outside
    · contradiction

theorem execute_post (rep : Rep m P) (tmp : Block m 16760064 u)
    (ran : execute m fuel = (r, some p)) :
    ∃ Q, intern P u = some (Q, p) ∧ Post m r P Q u p := by
  obtain ⟨_, Q, call, rfl⟩ := (execute_iff rep tmp).mp ran
  exact ⟨Q, call, realize_post rep tmp call⟩

/-- Connect the word-level execution to the existing semantic preservation
theorem. Old scalar references transport with `Ref.keep`. -/
theorem execute_sound {x : Expr} (rep : Rep m P) (ok : Valid P)
    (tmp : Block m 16760064 x.norm) (live : x.norm.Live)
    (ran : execute m fuel = (r, some p)) :
    ∃ Q, Post m r P Q x.norm p ∧ Grows P Q ∧ Ref Q p x := by
  obtain ⟨Q, call, post⟩ := execute_post rep tmp ran
  exact ⟨Q, post, intern_spec ok live call⟩

end FormLang.KernelLevel.Ram
