import FormLang.Architecture.ServiceResidentScrubRep

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

/-- A missing observation blocks SCAS. A nonzero observation retires it with ZF clear. -/
theorem bad_scan {pc a n i : Nat} {rd : Reader} {r : Regs} {ws ps : List Nat}
    (site : ∀ {m}, Text m → fetch m pc = some (.scas,3)) (zero : r 0 = 0)
    (lt : i < n) (safe : a+8*n < 2^64)
    (ok : ∀ j, j < i → rd ws (a+8*j) = some 0) (bad : rd ws (a+8*i) ≠ some 0) :
    let s := core pc (indexed r a n) ws ps
    let u := core pc (indexed r (a+8*i) (n-i)) ws (spanRev a i ps)
    Path rd s u i ∧ (rd ws (a+8*i) = none → act rd .scas 3 u = none) ∧
      (∀ v, rd ws (a+8*i) = some v → Path rd s
        {core (pc+3) (indexed r (a+8*(i+1)) (n-(i+1))) ws (spanRev a (i+1) ps)
          with zf := false} (i+1)) := by
  induction i generalizing a n ps with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
        span_succ] at bad ⊢
      refine ⟨.refl _, ?_, ?_⟩
      · intro miss
        have cursor : a+8 < 2^64 := by omega
        have count : n+1 < 2^64 := by omega
        simp [act, rep, core, show indexed r a (n+1) 1 = n+1 from rfl,
          show indexed r a (n+1) 7 = a from rfl, indexed_zero, zero, cursor, count, miss, guard]
      · intro v read
        have nz : v ≠ 0 := fun h => bad (h ▸ read)
        refine .step site (scas_first zero safe read) ?_
        rw [ite_eq_left (Or.inr nz), beq_eq_false_iff_ne.mpr nz]
        exact .refl _
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hit : rd ws a = some 0 := by simpa using ok 0 (by omega)
      have first := repeat_first (pc := pc) (ps := ps) true zero safe (fun _ => hit)
      simp only [ite_eq_right (show n ≠ 0 by omega), ite_true] at first
      rw [show a+8*(i+1) = a+8+8*i by omega] at bad
      obtain ⟨prefixPath, miss, mismatch⟩ := ih (a := a+8) (n := n) (ps := a::ps)
        (by omega) (by omega) (by
          intro j hj
          rw [show a+8+8*j = a+8*(j+1) by omega]
          exact ok _ (by omega)) bad
      simp only [span_succ a, Nat.succ_sub_succ_eq_sub,
        show a+8*(i+1) = a+8+8*i by omega,
        show a+8*(i+1+1) = a+8+8*(i+1) by omega]
      exact ⟨.step site first prefixPath, miss, fun v read => .step site first (mismatch v read)⟩

#print axioms bad_scan
end FormLang.Architecture.ServiceResidentWipe.Scrub
