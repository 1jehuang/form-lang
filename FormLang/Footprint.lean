import FormLang.Refine

/-!
# Memory footprint: peak and retained

Additive counts (copies, syscalls) live in `Cost`. Memory is not additive: what
matters is the *peak* (high-water mark) and what is *retained* afterwards.
A footprint model gives each layer's state a current usage, and each operation
its internal peak. Peaks compose by `max` along the state thread.
-/

namespace FormLang
variable {R : Type}

structure FModel (I : Iface R) where
  usage : I.St → Nat
  opPeak : I.Op → I.St → Nat
  /-- an operation's peak covers its start and end usage -/
  covers : ∀ o s, usage s ≤ opPeak o s ∧ usage (I.step o s).1 ≤ opPeak o s

variable {I : Iface R} (F : FModel I)

def iterPeak (f : I.St → Nat) (g : I.St → I.St) : Nat → I.St → Nat
  | 0, s => F.usage s
  | n + 1, s => max (f s) (iterPeak f g n (g s))

def peak : Prog I.Op I.St → I.St → Nat
  | .op o, s => F.opPeak o s
  | .skip, s => F.usage s
  | .seq p q, s => max (peak p s) (peak q (post I p s))
  | .ite c p q, s => if c s then peak p s else peak q s
  | .rep n p, s => iterPeak F (peak p) (post I p) n s

theorem peak_seq (p q : Prog I.Op I.St) (s : I.St) :
    peak F (.seq p q) s = max (peak F p s) (peak F q (post I p s)) := rfl

/-- The peak covers usage at the start and at the end of every program. -/
theorem peak_covers : ∀ (P : Prog I.Op I.St) s,
    F.usage s ≤ peak F P s ∧ F.usage (post I P s) ≤ peak F P s := by
  intro P
  induction P with
  | op o => exact F.covers o
  | skip => intro s; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | seq p q hp hq =>
    intro s
    have a := hp s; have b := hq (post I p s)
    simp only [peak]
    exact ⟨Nat.le_trans a.1 (Nat.le_max_left _ _), Nat.le_trans b.2 (Nat.le_max_right _ _)⟩
  | ite c p q hp hq =>
    intro s
    show _ ∧ F.usage (exec I.step (.ite c p q) s).1 ≤ _
    simp only [peak, exec]
    cases c s
    · exact hq s
    · exact hp s
  | rep n p hp =>
    intro s
    induction n generalizing s with
    | zero => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ n ih =>
      have a := hp s; have b := ih (post I p s)
      simp only [peak, iterPeak] at b ⊢
      exact ⟨Nat.le_trans a.1 (Nat.le_max_left _ _), Nat.le_trans b.2 (Nat.le_max_right _ _)⟩

/-- **Budgets compose.** If each part stays under the budget, so does the whole. -/
theorem peak_seq_le {p q : Prog I.Op I.St} {s : I.St} {b : Nat}
    (hp : peak F p s ≤ b) (hq : peak F q (post I p s) ≤ b) : peak F (.seq p q) s ≤ b :=
  Nat.max_le.mpr ⟨hp, hq⟩

/-- An operation is leak-free if it retains nothing. -/
def LeakFree (o : I.Op) : Prop := ∀ s, F.usage (I.step o s).1 = F.usage s

/-- **No leaks by construction.** Programs built from leak-free operations
retain nothing. -/
theorem no_leak (h : ∀ o, LeakFree F o) :
    ∀ (P : Prog I.Op I.St) s, F.usage (post I P s) = F.usage s := by
  intro P
  induction P with
  | op o => exact h o
  | skip => intro _; rfl
  | seq p q hp hq => intro s; show F.usage (post I q (post I p s)) = _; rw [hq, hp]
  | ite c p q hp hq =>
    intro s
    show F.usage (exec I.step (.ite c p q) s).1 = _
    simp only [exec]; cases c s
    · exact hq s
    · exact hp s
  | rep n p hp =>
    intro s
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      show F.usage (iterC (exec I.step p) n (exec I.step p s).1).1 = _
      exact (ih _).trans (hp s)

end FormLang
