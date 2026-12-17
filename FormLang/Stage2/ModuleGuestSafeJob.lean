import FormLang.Stage2.ModuleGuestSafeProof

/-! The first expansion check budgets the nonempty name, both delimiters
and the entire unexpanded line. The logic path separately checks every
additional premise and the final expanded record. -/
namespace FormLang.Stage2.ModuleGuest.Safety

structure Header (r : Row) (m : Mem) (h name n t : Nat) : Prop where
  own : Node h name
  lo : r.line ≤ m 5003
  lt : m 5003 < m 5004
  hi : m 5004 ≤ r.stop
  names : n ≤ 2100000 + (r.line-r.base)
  terms : t ≤ 2900000 + (r.line-r.base)

abbrev Ready (r : Row) (s : St) := Header r s.mem (s.regs R.heap) (s.regs R.name)
  (s.regs R.names) (s.regs R.terms)

private structure Kind (r : Row) (h name kind target split proof : Nat) : Prop where
  own : Node h name
  lo : r.line ≤ target
  hi : target < r.stop
  logic : kind = 4 → target < split ∧ split ≤ proof ∧ proof < r.stop

private abbrev Typed (r : Row) (s : St) := Kind r (s.regs R.heap) (s.regs R.name)
  (s.regs R.kind) (s.regs R.target) (s.regs R.split) (s.regs R.proof)

variable {r : Row} {s : St} {endAt : Nat}

private theorem job_nul (ok : OK r (s.regs R.target) s) (spec : Typed r s)
    (room : s.regs R.out + (r.stop-r.line) + 2 ≤ 2097152) (tail : Next r) : Guard B.job_nul s := by
  have := spec.lo
  have := spec.hi
  refine .store (by mod_bounds) (.assign (by mod_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_))
  · intro logic
    obtain ⟨lt,mid,hi⟩ := spec.logic (of_decide_eq_true logic)
    exact uses_start (ok.send (by omega)) spec.own spec.lo lt mid hi tail
  · have cost : s.regs R.out+1 + (r.stop-s.regs R.line) + 1 ≤ 2097152 := by
      rw [ok.line]; omega
    have pos : s.regs R.line < r.stop := by rw [ok.line]; omega
    exact fun _ => .assign trivial (.jump (payload ((ok.send (by omega)).mono
      (Nat.le_of_lt spec.hi)) pos cost tail))

private theorem job_name (ok : OK r (s.regs R.target) s) (spec : Typed r s)
    (last : s.mem 5004 = endAt) (pos : s.regs R.p < endAt) (hi : endAt ≤ r.stop)
    (room : s.regs R.out + (endAt-s.regs R.p) + (r.stop-r.line) + 2 ≤ 2097152)
    (tail : Next r) : Guard B.job_name s := by
  induction fuel : endAt - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    have := r.cap
    have := ok.out.1
    have same (v : Nat) : Isa.upd s.mem (s.regs R.out) v 5004 = endAt :=
      (ite_eq_right (show 5004 ≠ s.regs R.out by omega)).trans last
    refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
      (.branch (by mod_bounds) ?_ ?_)))
    · intro more
      have cont : s.regs R.p+1 < Isa.upd s.mem (s.regs R.out) (s.mem (s.regs R.p)) 5004 :=
        of_decide_eq_true more
      rw [same] at cont
      have cost : s.regs R.out+1 + (endAt-(s.regs R.p+1)) + (r.stop-r.line) + 2 ≤
          2097152 := by omega
      exact ih (endAt-(s.regs R.p+1)) (by omega) (ok.send (by omega)) spec (same _) cont cost rfl
    · have cost : s.regs R.out+1 + (r.stop-r.line) + 2 ≤ 2097152 := by omega
      exact fun _ => job_nul (ok.send (by omega)) spec cost tail

private theorem job (ok : OK r (s.regs R.target) s) (head : Ready r s) (spec : Typed r s)
    (tail : Next r) : Guard B.job s := by
  have := ok.out
  have := ok.line
  have := ok.stop
  have := r.cap
  have := spec.lo
  have := spec.hi
  have := head.lt
  have := head.hi
  have endCap : s.mem (5004 : Fin (2^64)).val ≤ r.stop := head.hi
  refine .either ⟨trivial,trivial⟩ .bad_import (.branch (by mod_bounds) (fun _ => .bounds) ?_)
  intro fits
  have bound : ¬ (s.regs R.out + s.regs R.stop - s.regs R.line + s.mem 5004 - s.mem 5003 + 3 >
      2097152) := of_decide_eq_false fits
  have cost : s.regs R.out+1 + (s.mem 5004-s.mem 5003) + (r.stop-r.line) + 2 ≤
      2097152 := by omega
  have low : Isa.upd s.mem (s.regs R.out) (s.regs R.kind) 5003 < s.mem 5004 := by
    rw [Isa.upd,ite_eq_right (by omega)]; exact head.lt
  have same : Isa.upd s.mem (s.regs R.out) (s.regs R.kind) 5004 = s.mem 5004 :=
    ite_eq_right (by omega)
  refine .store (by mod_bounds) (.assign (by mod_bounds) (.assign (by mod_bounds)
    (.label (job_name (ok.send (by omega)) spec same low head.hi ?_ tail))))
  change s.regs R.out+1 + (s.mem 5004-Isa.upd s.mem (s.regs R.out) (s.regs R.kind) 5003) +
    (r.stop-r.line) + 2 ≤ 2097152
  rw [Isa.upd,ite_eq_right (by omega)]; exact cost

theorem affine (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (hi : s.regs R.target < r.stop) (tail : Next r) :
    Guard B.affine s := by
  refine .either ⟨trivial,trivial⟩ .invalid (.assign trivial (.jump (job ok head
    ⟨head.own,lo,hi,?_⟩ tail)))
  intro impossible
  exact False.elim ((show 5 ≠ 4 by decide) impossible)

private theorem trim (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (mid : s.regs R.split ≤ s.regs R.proof)
    (hi : s.regs R.proof < r.stop) (tail : Next r) : Guard B.trim s := by
  induction fuel : s.regs R.split using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_
    intro keep
    have lt : s.regs R.target < s.regs R.split := Nat.lt_of_not_ge (of_decide_eq_false keep)
    have := r.cap
    refine .either (by mod_bounds) (job ok head ⟨head.own,lo,by omega,fun _ => ⟨lt,mid,hi⟩⟩ tail)
      (.assign ⟨trivial,trivial⟩ (.jump ?_))
    have bound : s.regs R.split-1 ≤ s.regs R.proof := by omega
    exact ih (s.regs R.split-1) (by omega) ok head lo bound hi rfl

theorem logic (ok : OK r (s.regs R.target) s) (head : Ready r s)
    (lo : r.line ≤ s.regs R.target) (mid : s.regs R.split ≤ s.regs R.p) (tail : Next r) :
    Guard B.logic s := by
  refine .branch ⟨trivial,trivial⟩ (fun _ => .invalid) ?_
  intro live
  have lt : s.regs R.p < s.regs R.stop := Nat.lt_of_not_ge (of_decide_eq_false live)
  rw [ok.stop] at lt
  exact .assign trivial (.assign trivial (.label (trim ok head lo mid lt tail)))

end FormLang.Stage2.ModuleGuest.Safety
