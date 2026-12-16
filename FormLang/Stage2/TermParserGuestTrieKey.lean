import FormLang.Stage2.TermSourceLex

/-! The rolling key in `parse.form` wraps as a 64-bit word. Its eight
comparisons are guarded by a length test, so the only values consulted
are exact base-128 encodings. No bound on the length of an ordinary
identifier, nor collision-freedom of the rolling key, is assumed. -/
namespace FormLang.Stage2.TermParserGuest.Trie
open TermSource (Bytes Tag letter initial digit ascii classify keyword)

def radix (w : Bytes) : Nat := w.foldl (fun n c => 128*n + c) 0

theorem radix_snoc (w : Bytes) (c : Nat) : radix (w ++ [c]) = 128 * radix w + c := by
  simp [radix]

private theorem snoc {P : Bytes → Prop} (nil : P [])
    (step : ∀ xs c, P xs → P (xs ++ [c])) (xs : Bytes) : P xs := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact nil
  | cons c ys ih => rw [List.reverse_cons]; exact step _ _ ih

private theorem range {c : Nat} (ok : letter c = true) : 0 < c ∧ c < 128 := by
  simp [letter,initial,digit] at ok; omega

private theorem radix_lt {w : Bytes} (ok : ∀ c ∈ w, letter c = true) : radix w < 128^w.length := by
  induction w using snoc with
  | nil => decide
  | step w c ih =>
    have := range (ok c (by simp))
    have := ih fun d hd => ok d (List.mem_append_left _ hd)
    rw [radix_snoc,List.length_append,List.length_singleton,Nat.pow_succ]; omega

private theorem radix_inj {w v : Bytes} (ok : ∀ c ∈ w, letter c = true)
    (good : ∀ c ∈ v, letter c = true) (eq : radix w = radix v) : w = v := by
  induction w using snoc generalizing v with
  | nil =>
    induction v using snoc with
    | nil => rfl
    | step v d _ =>
      have := range (good d (by simp))
      rw [radix_snoc,show radix [] = 0 by rfl] at eq; omega
  | step w c ih =>
    have := range (ok c (by simp))
    rw [radix_snoc] at eq
    induction v using snoc with
    | nil => rw [show radix [] = 0 by rfl] at eq; omega
    | step v d _ =>
      have := range (good d (by simp))
      rw [radix_snoc] at eq
      rw [ih (fun i h => ok i (List.mem_append_left _ h))
        (fun i h => good i (List.mem_append_left _ h)) (by omega), show c = d by omega]

/-- Zero is a sentinel for the branch bypassing all comparisons. -/
def guarded (w : Bytes) := if w.length > 7 then 0 else radix w % 2^64

private theorem compare {w : Bytes} (ok : ∀ c ∈ w, letter c = true) (v : Bytes) (n : Nat)
    (good : ∀ c ∈ v, letter c = true) (short : v.length ≤ 7) (key : radix v = n) (nz : n ≠ 0) :
    guarded w = n ↔ w = v := by
  unfold guarded
  split
  · exact iff_of_false (Ne.symm nz) (by intro eq; rw [← eq] at short; omega)
  have small : radix w < 2^64 := Nat.lt_of_lt_of_le (radix_lt ok)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (show w.length ≤ 7 by omega)) (by decide))
  rw [Nat.mod_eq_of_lt small,← key]
  exact ⟨radix_inj ok good,fun eq => congrArg radix eq⟩

def dispatchKey (k : Nat) : Option Tag :=
  if k = 1651430 then some (.decl .defn)
  else if k = 513774154724077 then some (.decl .thm)
  else if k = 12665 then some .byKw
  else if k = 244939117 then some .termKw
  else if k = 3534730327660 then some (.binder false)
  else if k = 1686254 then some (.binder true)
  else if k = 169654256 then some (.sort 0)
  else if k = 178157669 then some (.sort 1)
  else none

/-- A fall-through excludes exactly the bare `Type` and all seven other
keywords. Whether a numeric suffix is reserved still depends on reading
*every* subsequent digit. -/
theorem dispatchKey_spec {w : Bytes} (ok : ∀ c ∈ w, letter c = true) :
    match dispatchKey (guarded w) with
    | some tag => classify w = some tag
    | none => keyword w = none ∧ w ≠ ascii "Type" := by
  unfold dispatchKey
  simp only [compare ok (ascii "def") 1651430 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "theorem") 513774154724077 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "by") 12665 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "term") 244939117 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "forall") 3534730327660 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "fun") 1686254 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "Prop") 169654256 (by decide) (by decide) rfl (by decide),
    compare ok (ascii "Type") 178157669 (by decide) (by decide) rfl (by decide)]
  by_cases d : w = ascii "def"
  · rw [ite_eq_left d,d]; rfl
  rw [ite_eq_right d]
  by_cases t : w = ascii "theorem"
  · rw [ite_eq_left t,t]; rfl
  rw [ite_eq_right t]
  by_cases b : w = ascii "by"
  · rw [ite_eq_left b,b]; rfl
  rw [ite_eq_right b]
  by_cases m : w = ascii "term"
  · rw [ite_eq_left m,m]; rfl
  rw [ite_eq_right m]
  by_cases p : w = ascii "forall"
  · rw [ite_eq_left p,p]; rfl
  rw [ite_eq_right p]
  by_cases f : w = ascii "fun"
  · rw [ite_eq_left f,f]; rfl
  rw [ite_eq_right f]
  by_cases prop : w = ascii "Prop"
  · rw [ite_eq_left prop,prop]; rfl
  rw [ite_eq_right prop]
  by_cases ty : w = ascii "Type"
  · rw [ite_eq_left ty,ty]; rfl
  rw [ite_eq_right ty]
  exact ⟨by simp [keyword,d,t,b,m,p,f,prop],ty⟩

end FormLang.Stage2.TermParserGuest.Trie
