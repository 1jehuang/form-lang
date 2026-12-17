import FormLang.Stage2.ModuleGuestSafeRules

/-! The same base-128 keyword loop runs for first words and after `by`.
Only the nine-byte limit and the earlier ASCII scan are used here, not a
promise that a recognized keyword will be found. -/
namespace FormLang.Stage2.ModuleGuest.Safety

/-- Registers live across a search for a line end or keyword. -/
structure Stable (src : St) (m : Nat → Nat) (last root line mode out names terms heap name target split : Nat) :
    Prop where
  mem : m = src.mem
  last : last = src.regs R.end
  root : root = src.regs R.root
  line : line = src.regs R.line
  mode : mode = src.regs R.mode
  out : out = src.regs R.out
  names : names = src.regs R.names
  terms : terms = src.regs R.terms
  heap : heap = src.regs R.heap
  name : name = src.regs R.name
  target : target = src.regs R.target
  split : split = src.regs R.split

abbrev Fixed (src s : St) := Stable src s.mem (s.regs R.end) (s.regs R.root) (s.regs R.line)
  (s.regs R.mode) (s.regs R.out) (s.regs R.names) (s.regs R.terms) (s.regs R.heap)
  (s.regs R.name) (s.regs R.target) (s.regs R.split)

theorem Stable.refl (s : St) : Fixed s s := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Dispatch (src : St) (start stop : Nat) := ∀ {s : St}, Fixed src s → s.regs R.start = start →
  s.regs R.stop = stop → start ≤ s.regs R.p → s.regs R.p ≤ stop → Guard B.dispatch s

private def Another (src : St) (start stop p : Nat) := ∀ {s : St}, Fixed src s →
  s.regs R.start = start → s.regs R.stop = stop → s.regs R.p = p+1 →
  s.regs R.key < 128^(p+1-start) → Guard B.letter s

variable {src s : St} {start stop : Nat}

private theorem key_step {p k ch : Nat} (lo : start ≤ p) (short : p < start+9)
    (key : k < 128^(p-start)) (small : ch ≤ 127) :
    128*k+ch < 2^64 ∧ 128*k+ch < 128^(p+1-start) := by
  have cap : 128^(p-start) ≤ 128^8 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show p+1-start = p-start+1 by omega,Nat.pow_succ]
  omega

private def twice : NamedControl.Cmd 23 :=
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key)))

private theorem triple {q : Cursor} (fit : 8*s.regs R.key < 2^64)
    (tail : Guard q (setReg s R.key (8*s.regs R.key))) : Guard (twice :: twice :: twice :: q) s := by
  have get (u : St) (v : Nat) : (setReg u R.key v).regs R.key = v := rfl
  have put (u : St) (a b : Nat) : setReg (setReg u R.key a) R.key b = setReg u R.key b := by
    refine NamedScalar.State.ext ?_ rfl
    funext i
    by_cases h : i = R.key <;> simp [setReg,h]
  iterate 3 refine .assign (by mod_bounds) ?_
  simp only [NamedScalar.Expr.eval,NamedScalar.Op.eval,Nat.add_eq,get,put]
  exact (show ∀ k, k = 8*s.regs R.key → Guard q (setReg s R.key k) from
    fun _ eq => eq.symm ▸ tail) _ (by omega)

private theorem accumulate (keep : Fixed src s) (first : s.regs R.start = start)
    (last : s.regs R.stop = stop) (lo : start ≤ s.regs R.p) (hi : s.regs R.p < stop)
    (cap : stop ≤ 9286433) (key : s.regs R.key < 128^(s.regs R.p-start))
    (small : s.regs R.ch ≤ 127) (tail : Dispatch src start stop)
    (step : Another src start stop (s.regs R.p)) : Guard B.accumulate s := by
  refine .branch (by mod_bounds) (fun _ => .assign trivial (.label (tail keep first last lo
    (Nat.le_of_lt hi)))) ?_
  intro short
  have len : s.regs R.p < s.regs R.start+9 := Nat.lt_of_not_ge (of_decide_eq_false short)
  rw [first] at len
  obtain ⟨fit,bound⟩ := key_step lo len key small
  refine triple (by omega) (triple (show 8*(8*s.regs R.key) < 2^64 by omega) ?_)
  iterate 2 refine .assign (by mod_bounds) ?_
  refine .jump (step keep first last rfl ?_)
  mod_bounds

private theorem letter (keep : Fixed src s) (first : s.regs R.start = start)
    (last : s.regs R.stop = stop) (lo : start ≤ s.regs R.p) (hi : s.regs R.p ≤ stop)
    (cap : stop ≤ 9286433) (key : s.regs R.key < 128^(s.regs R.p-start))
    (ascii : ∀ i, start ≤ i → i < stop → src.mem i ≤ 127)
    (tail : Dispatch src start stop) : Guard B.letter s := by
  induction fuel : stop - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => tail keep first last lo hi) ?_
    intro notEnd
    have diff : s.regs R.p ≠ s.regs R.stop := of_decide_eq_false notEnd
    have lt : s.regs R.p < stop := by omega
    have step : Another src start stop (s.regs R.p) := by
      intro t held a b pos bound
      have bound' : t.regs R.key < 128^(t.regs R.p-start) := by rwa [pos]
      exact ih (stop - t.regs R.p) (by omega) held a b (by omega) (by omega) bound' rfl
    have ch : s.mem (s.regs R.p) ≤ 127 := by rw [keep.mem]; exact ascii _ lo lt
    let t := setReg s R.ch (s.mem (s.regs R.p))
    have done : Guard B.dispatch t := tail keep first last lo hi
    have more : Guard B.accumulate t := accumulate keep first last lo lt cap key ch tail step
    exact .assign (by mod_bounds) (.either ⟨trivial,trivial⟩ done (.either ⟨trivial,trivial⟩ more
      (.either ⟨trivial,trivial⟩ more (.either ⟨trivial,trivial⟩ done (.label more)))))

theorem keyword (keep : Fixed src s) (first : s.regs R.p = start) (last : s.regs R.stop = stop)
    (lo : start ≤ stop) (cap : stop ≤ 9286433)
    (ascii : ∀ i, start ≤ i → i < stop → src.mem i ≤ 127) (tail : Dispatch src start stop) :
    Guard B.keyword s := by
  have zero : 0 < 128^(s.regs R.p-start) := by rw [first,Nat.sub_self]; decide
  exact .assign trivial (.assign trivial (.label (letter keep first last (Nat.le_of_eq first.symm)
    (Nat.le_trans (Nat.le_of_eq first) lo) cap zero ascii tail)))

end FormLang.Stage2.ModuleGuest.Safety
