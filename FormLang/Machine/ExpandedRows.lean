import FormLang.Machine.VectorCheck
namespace FormLang.Machine.ExpandedRows
open Simd Simd.Relocation

variable {p g : List Row} {code : List Nat}

private theorem layout (sites : ∀ i (h : i < g.length), VectorMixed.Site p code i g[i])
    (i : Nat) (hi : i ≤ g.length) : oldPC g i = oldPC p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have lt : i < g.length := hi
    rw [oldPC_succ (List.getElem?_eq_getElem lt), ih (Nat.le_of_lt lt)]
    generalize hr : g[i] = r
    have s := sites i lt
    rw [hr] at s
    cases s with
    | setup _ src _ | vector _ src _ | basic _ src | control _ src _ _ _ _ _ =>
      rw [oldPC_succ src] <;> rfl

private theorem undo {i : Nat} {r : Row} (s : VectorMixed.Site p code i r)
    (pc : ∀ k, k ≤ p.length → oldPC g k = oldPC p k) (lt : i < p.length) :
    p[i]? = some (VectorCheck.expand g i r) := by
  cases s with
  | setup _ src _ | vector _ src _ | basic _ src => exact src
  | @control e m q j _ src _ last orig compact _ =>
    have delta : (oldPC g ((i : Int) + signed e.back q).toNat : Int) - oldPC g i =
        signed e.back m := by
      rw [compact, Int.toNat_natCast, pc j last, pc i (Nat.le_of_lt lt)]
      omega
    rw [src]
    cases e with
    | jump b => simp only [VectorCheck.expand, Edge.instr, Edge.back] at delta ⊢; rw [delta]
    | cond d => simp [VectorCheck.expand, Edge.instr, Edge.back, signed] at delta ⊢; exact delta.symm

private theorem collect (f : Nat → Option Row) (n : Nat)
    (ok : ∀ i, i < n → ∃ r, f i = some r ∧ VectorMixed.Site p code i r) :
    ∃ g, (List.range n).mapM f = some g ∧ g.length = n ∧
      ∀ i (h : i < g.length), VectorMixed.Site p code i g[i] := by
  induction n with
  | zero => exact ⟨[], rfl, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨g, hit, len, sites⟩ := ih fun i h => ok i (by omega)
    obtain ⟨r, read, site⟩ := ok n (by omega)
    refine ⟨g ++ [r], ?_, by simp [len], ?_⟩
    · simp [List.range_succ, List.mapM_append, hit, read]
    intro i h
    by_cases lt : i < g.length
    · rw [List.getElem_append_left lt]
      exact sites i lt
    · simp at h
      have eq : i = n := by omega
      subst i
      rw [List.getElem_append_right (by omega)]
      simpa [len] using site

theorem restore {p : List Row} {rows : List (List Nat)} {raw : List Nat}
    (pr : VectorMixed.Program p rows raw) :
    ∃ g, (List.range p.length).mapM (VectorMixed.fetchRow rows.flatten) = some g ∧
      g.mapIdx (VectorCheck.expand g) = p := by
  obtain ⟨g, hit, len, sites⟩ := collect (VectorMixed.fetchRow rows.flatten) p.length
    (fun _ lt => pr.site lt)
  refine ⟨g, hit, List.ext_getElem (by simp [len]) ?_⟩
  intro i _ lt
  rw [List.getElem_mapIdx]
  have h := undo (sites i (by omega)) (g := g) (fun k hk => layout sites k (by omega)) lt
  rw [List.getElem?_eq_getElem lt] at h
  exact (Option.some.inj h).symm

end FormLang.Machine.ExpandedRows
