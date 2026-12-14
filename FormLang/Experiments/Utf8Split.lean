import FormLang.Experiments.Utf8Spec

namespace FormLang.Utf8.Split

/-- EOF or a non-continuation. No validity assumption on either side. -/
def Boundary : List UInt8 → Prop
  | [] => True
  | b :: _ => ¬ Cont b

private theorem join {xs ys : List UInt8} (hx : Valid xs) (hy : Valid ys) :
    Valid (xs ++ ys) := by
  induction hx with
  | nil => exact hy
  | ascii a _ ih => exact .ascii a ih
  | two a b _ ih => exact .two a b ih
  | three a b _ ih => exact .three a b ih
  | four a b c _ ih => exact .four a b c ih

private theorem peel {xs ys : List UInt8} {b : UInt8} {bs : List UInt8}
    (h : b :: bs = xs ++ ys) (safe : Boundary ys) (hb : Cont b) :
    ∃ zs, xs = b :: zs ∧ bs = zs ++ ys := by
  cases xs with
  | nil => simp at h; subst ys; exact False.elim (safe hb)
  | cons x xs => simp at h; exact ⟨xs, by rw [h.1], h.2⟩

private theorem separate {zs : List UInt8} (h : Valid zs) (xs ys : List UInt8)
    (eq : zs = xs ++ ys) (safe : Boundary ys) : Valid xs ∧ Valid ys := by
  have whole := h
  induction h generalizing xs <;> cases xs
  all_goals try (rw [eq, List.nil_append] at whole; exact ⟨.nil, whole⟩)
  all_goals
    simp only [List.cons_append, List.cons.injEq, reduceCtorEq] at eq
  all_goals obtain ⟨rfl, e⟩ := eq
  case ascii ih xs => exact ⟨.ascii (by assumption) (ih _ e (by assumption)).1, (ih _ e (by assumption)).2⟩
  case two a b _ ih xs =>
    obtain ⟨_, rfl, e1⟩ := peel e safe b
    exact ⟨.two a b (ih _ e1 (by assumption)).1, (ih _ e1 (by assumption)).2⟩
  case three a b _ ih xs =>
    obtain ⟨_, rfl, e1⟩ := peel e safe (show Cont _ from by unfold Three at a; unfold Cont; unfold Cont at *; omega)
    obtain ⟨_, rfl, e2⟩ := peel e1 safe b
    exact ⟨.three a b (ih _ e2 (by assumption)).1, (ih _ e2 (by assumption)).2⟩
  case four a b c _ ih xs =>
    obtain ⟨_, rfl, e1⟩ := peel e safe (show Cont _ from by unfold Four at a; unfold Cont; unfold Cont at *; omega)
    obtain ⟨_, rfl, e2⟩ := peel e1 safe b
    obtain ⟨_, rfl, e3⟩ := peel e2 safe c
    exact ⟨.four a b c (ih _ e3 (by assumption)).1, (ih _ e3 (by assumption)).2⟩

theorem valid_append (xs ys : List UInt8) (safe : Boundary ys) :
    Valid (xs ++ ys) ↔ Valid xs ∧ Valid ys :=
  ⟨fun h => separate h xs ys rfl safe, fun h => join h.1 h.2⟩

/-- Shift a nominal cut right, even through malformed runs, to EOF or
    the first byte that is not a continuation. -/
def advance (left : List UInt8) : List UInt8 → List UInt8 × List UInt8
  | [] => (left, [])
  | b :: bs => if 128 ≤ b.toNat ∧ b.toNat < 192 then advance (left ++ [b]) bs
               else (left, b :: bs)

theorem advance_spec (left right : List UInt8) :
    (advance left right).1 ++ (advance left right).2 = left ++ right ∧
    Boundary (advance left right).2 := by
  induction right generalizing left with
  | nil => exact ⟨rfl, trivial⟩
  | cons b bs ih =>
    rw [advance]
    split
    · simpa using ih (left ++ [b])
    · exact ⟨rfl, by assumption⟩

/-- Offsets are relative to the remaining suffix, saturated at its length.
    Empty shards are allowed, including at EOF. -/
def shards (xs : List UInt8) : List Nat → List (List UInt8)
  | [] => [xs]
  | k :: ks =>
    let cut := advance (xs.take k) (xs.drop k)
    cut.1 :: shards cut.2 ks

theorem shards_iff (xs : List UInt8) (cuts : List Nat) :
    (∀ part ∈ shards xs cuts, Valid part) ↔ Valid xs := by
  induction cuts generalizing xs with
  | nil => simp [shards]
  | cons k ks ih =>
    have ⟨eq, safe⟩ := advance_spec (xs.take k) (xs.drop k)
    simp only [shards, List.forall_mem_cons, ih, ← valid_append _ _ safe, eq, List.take_append_drop]

end FormLang.Utf8.Split
