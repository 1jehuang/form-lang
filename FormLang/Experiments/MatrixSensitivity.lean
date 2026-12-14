import FormLang.Experiments.MatrixReads

namespace FormLang.MatrixReads

open MyersUnary

variable {m : Nat} {n : Fin m → Nat} {i j u v : Fin m}

private theorem left_sensitive (ne : i ≠ j) (hj : 0 < n j) (k : Fin (n i)) :
    ∃ x y : Input n, x ⟨i, k⟩ ≠ y ⟨i, k⟩ ∧ (∀ b, b ≠ ⟨i, k⟩ → x b = y b) ∧ target x i j ≠ target y i j := by
  -- Start with no matching symbols, so even the longer word has room for a match.
  let x : Input n := fun b => if b.1 = i then 1 else 0
  let y : Input n := fun b => if b = ⟨i, k⟩ then 0 else x b
  refine ⟨x, y, by simp [x, y], fun b h => by simp [y, h], ?_⟩
  have xj : word x j = List.replicate (n j) 0 := by
    apply List.ext_getElem <;> simp [word, x, ne.symm]
  have yj : word y j = List.replicate (n j) 0 := by
    apply List.ext_getElem <;> simp [word, y, x, ne.symm]
  have absent : (0 : UInt8) ∉ word x i := by simp [word, x]
  have present : (0 : UInt8) ∈ word y i := List.mem_ofFn.mpr ⟨k, by simp [y]⟩
  have pos := List.count_pos_iff.mpr present
  have len : (word x i).length = (word y i).length := by simp [word]
  have bound := List.count_le_length (a := (0 : UInt8)) (l := word y i)
  rw [target, target, symmetric (word x i), symmetric (word y i), xj, yj, unary, unary,
    List.count_eq_zero_of_not_mem absent, len]
  omega

/-- Every address of either nonempty word can change this output by itself. -/
theorem pair_sensitive (ne : i ≠ j) (hi : 0 < n i) (hj : 0 < n j)
    (a : Address n) (ha : a.1 = i ∨ a.1 = j) :
    ∃ x y : Input n, x a ≠ y a ∧ (∀ b, b ≠ a → x b = y b) ∧ target x i j ≠ target y i j := by
  obtain ⟨r, k⟩ := a
  change r = i ∨ r = j at ha
  rcases ha with rfl | rfl
  · exact left_sensitive ne hj k
  · obtain ⟨x, y, flip, h, diff⟩ := left_sensitive ne.symm hi k
    refine ⟨x, y, flip, h, ?_⟩
    rw [target, target, symmetric (word x i), symmetric (word y i)]
    exact diff

/-- A different unordered pair cannot compute the same function of the input. -/
theorem pair_distinct (ne : i ≠ j) (hi : 0 < n i) (hj : 0 < n j)
    (different : ¬ ((i = u ∧ j = v) ∨ (i = v ∧ j = u))) :
    (fun x : Input n => target x i j) ≠ (fun x => target x u v) := by
  intro same
  have covers (r : Fin m) (hr : r = i ∨ r = j) (len : 0 < n r) : r = u ∨ r = v := by
    obtain ⟨x, y, _, agree, diff⟩ := pair_sensitive ne hi hj ⟨r, ⟨0, len⟩⟩ hr
    apply Decidable.byContradiction
    intro miss
    have unchanged (s : Fin m) (hs : r ≠ s) : word x s = word y s := by
      unfold word
      congr 1
      exact funext fun k => agree ⟨s, k⟩ fun e => hs (congrArg Sigma.fst e.symm)
    apply diff
    change (fun z : Input n => target z i j) x = (fun z : Input n => target z i j) y
    rw [same]
    simp only [target, unchanged u (fun e => miss (.inl e)), unchanged v (fun e => miss (.inr e))]
  have := covers i (.inl rfl) hi
  have := covers j (.inr rfl) hj
  grind

end FormLang.MatrixReads
