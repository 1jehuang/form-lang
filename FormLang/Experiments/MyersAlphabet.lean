import FormLang.Levenshtein.Unary

/-! A certificate for exact edit distance without a full Myers sweep.
If a pattern character is outside the text alphabet, it cannot match. We
can pay one substitution for it at any aligned position. Match all other
characters in order, reserving one text position per substitution. -/
namespace FormLang.MyersAlphabet
open MyersUnary

variable (allowed : UInt8 → Bool)

def potential (p : List UInt8) : Nat := (p.filter allowed).length

/-- At most one text position can be free per potentially matching byte. -/
theorem bound (p t : List UInt8) (covers : ∀ c ∈ t, allowed c = true) :
    t.length ≤ distance p t + potential allowed p := by
  induction p generalizing t with
  | nil => simp [distance]
  | cons x xs ih =>
    induction t with
    | nil => simp
    | cons y ys inner =>
      have tail : ∀ c ∈ ys, allowed c = true := fun c hc => covers c (List.mem_cons_of_mem _ hc)
      have left := ih (y::ys) covers
      have diag := ih ys tail
      have up := inner tail
      have hy := covers y (by simp)
      rw [distance]
      simp only [potential, List.filter_cons, List.length_cons] at left diag up ⊢
      by_cases eq : x = y
      · subst x; simp only [hy, ite_true, List.length_cons] at up ⊢; omega
      · cases hx : allowed x <;> simp [hx,eq] at up ⊢ <;> omega

/-- A successful scan yields a witness; failure says nothing about distance. -/
def accept : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _::_, [] => false
  | x::xs, y::ys =>
    if !allowed x || x == y then accept xs ys else accept (x::xs) ys

theorem witness (p t : List UInt8) (hit : accept allowed p t = true) :
    distance p t + potential allowed p ≤ t.length := by
  induction t generalizing p with
  | nil => cases p <;> simp_all [accept, distance, potential]
  | cons y ys ih =>
    cases p with
    | nil => simp [distance,potential]
    | cons x xs =>
      rw [accept] at hit
      rw [distance, List.length_cons]
      split at hit
      · have prev := ih xs hit
        simp only [potential, List.filter_cons] at prev ⊢
        rename_i step
        cases hx : allowed x <;> simp [hx] at step ⊢ <;> split <;> omega
      · have prev := ih (x::xs) hit
        omega

/-- Byte membership can be over-approximated, e.g. by a common interval for
    all texts in a batch. A wider interval can only lose opportunities. -/
theorem exact (p t : List UInt8) (covers : ∀ c ∈ t, allowed c = true)
    (hit : accept allowed p t = true) :
    distance p t = t.length - potential allowed p := by
  have := bound allowed p t covers
  have := witness allowed p t hit
  omega

end FormLang.MyersAlphabet
