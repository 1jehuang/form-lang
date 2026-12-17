import FormLang.Stage2.TermUniverseJoins

/-!
# A reserved palette of finite conditional observations

The color of an output can remember an arbitrary finite demand on a
condition, the chosen side, and the original color. All input lists of
an observation are unchanged. Thus painting commutes with application.
The colors 0, 1 and 2, and all odd colors from 3 on, are left free.
-/
namespace FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Palette

private def pack (i j : Nat) : Nat := (i+j)*(i+j) + i

private theorem pack_lt {i j k l : Nat} (h : i+j < k+l) : pack i j < pack k l := by
  have e : i+j+1 ≤ k+l := h
  have m := Nat.mul_le_mul e e
  rw [Nat.add_mul _ 1 _, Nat.one_mul, Nat.mul_add _ _ 1, Nat.mul_one] at m
  unfold pack
  omega

private theorem pack_inj {i j k l : Nat} (h : pack i j = pack k l) : i = k ∧ j = l := by
  have s : i+j = k+l := Nat.le_antisymm (Nat.le_of_not_lt fun lt =>
    Nat.ne_of_lt (pack_lt lt) h.symm) (Nat.le_of_not_lt fun lt => Nat.ne_of_lt (pack_lt lt) h)
  unfold pack at h
  rw [s] at h
  exact ⟨Nat.add_left_cancel h, by omega⟩

mutual
  private def number : Token → Nat
    | .atom n => 2*n
    | .arr a b => 2*pack (numbers a) (number b) + 1

  private def numbers : List Token → Nat
    | [] => 0
    | t :: ts => pack (number t) (numbers ts) + 1
end

mutual
  private theorem number_inj (t u : Token) : number t = number u → t = u := by
    cases t with
    | atom n => cases u <;> simp only [number] <;> intro h <;> first | omega | congr 1; omega
    | arr a b =>
      cases u with
      | atom => simp only [number]; omega
      | arr c d =>
        simp only [number]
        intro h
        obtain ⟨l, r⟩ := pack_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj h))
        rw [numbers_inj a c l, number_inj b d r]

  private theorem numbers_inj (l m : List Token) : numbers l = numbers m → l = m := by
    cases l with
    | nil => cases m <;> simp [numbers]
    | cons t ts =>
      cases m with
      | nil => simp [numbers]
      | cons u us =>
        intro h
        obtain ⟨l, r⟩ := pack_inj (Nat.succ.inj h)
        rw [number_inj t u l, numbers_inj ts us r]
end

/-- A disjoint even color above 2. No truth test is performed here. -/
def paint (a : List Token) (v : Bool) (n : Nat) := 2 * pack (numbers a) (pack v.toNat n) + 4

variable {a b : List Token} {v w : Bool} {i j : Nat} {t u : Token}

theorem paint_inj (eq : paint a v i = paint b w j) : a = b ∧ v = w ∧ i = j := by
  have e : pack (numbers a) (pack v.toNat i) = pack (numbers b) (pack w.toNat j) := by
    unfold paint at eq
    omega
  obtain ⟨l, r⟩ := pack_inj e
  exact ⟨numbers_inj a b l, bit_eq_of_tag (pack_inj r).1, (pack_inj r).2⟩

theorem paint_high (a : List Token) (v : Bool) (n : Nat) : 2 < paint a v n := by
  unfold paint
  omega

theorem paint_odd (a : List Token) (v : Bool) (n k : Nat) : paint a v n ≠ 2*k + 3 := by
  unfold paint
  omega

/-- Replace only the output color, including below arbitrary arrows. -/
def dye (n : Nat) : Token → Token
  | .atom _ => .atom n
  | .arr a r => .arr a (dye n r)

theorem dye_color (n : Nat) (t : Token) : (dye n t).color = n := by
  cases t with
  | atom => rfl
  | arr _ r => exact dye_color n r

theorem undye (n : Nat) (t : Token) : dye t.color (dye n t) = t := by
  cases t with
  | atom => rfl
  | arr l r => exact congrArg (Token.arr l) (undye n r)

theorem dye_entails (n : Nat) (h : Token.Entails t u) : Token.Entails (dye n t) (dye n u) := by
  induction h with
  | refl => exact .refl
  | trans _ _ a b => exact a.trans b
  | nil _ h => exact .nil h
  | cons m h _ _ ih => exact .cons m h ih
  | expand => exact .expand
  | fold => exact .fold

end FormLang.Stage2.TermKernel.TermAlgebra.Ordered.Palette
