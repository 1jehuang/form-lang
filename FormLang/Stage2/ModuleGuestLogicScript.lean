import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract

/-! The parser splits the script on semicolons. The guest instead reads a
single unbroken slice. Rejoin the parts, preserving both the delimiter that
stops a name and any empty parts after the first non-use command. -/
namespace FormLang.Stage2.ModuleGuest.Expansion
open ProofJobs ProofSource

variable {part n xs : Cells} {parts : List Cells}

abbrev join (parts : List Cells) := [59].intercalate parts

def HasUse (xs : Cells) : Prop :=
  ∃ c rest, xs = 117 :: 115 :: 101 :: c :: rest ∧ c ≤ 32

private theorem use_iff : HasUse xs ↔ token xs = ascii "use" ∧ xs.length > 3 := by
  constructor
  · rintro ⟨c,rest,rfl,small⟩
    change token _ = [117,115,101] ∧ _
    simp [token,space,small]
  · rintro ⟨key,len⟩
    let test := fun c => !space c
    have eq : xs = [117,115,101] ++ xs.dropWhile test := by
      change xs.takeWhile test = [117,115,101] at key
      rw [←key,List.takeWhile_append_dropWhile]
    have head := List.head?_dropWhile_not test xs
    cases tail : xs.dropWhile test with
    | nil => rw [tail] at eq; rw [eq] at len; contradiction
    | cons c cs =>
      rw [tail] at eq head
      exact ⟨c,cs,eq,by simpa [test,space] using head⟩

private theorem stop_at (p : Nat → Bool) (sep : p 59 = false) (xs ys : Cells) :
    (xs ++ 59 :: ys).takeWhile p = xs.takeWhile p ∧
    (xs ++ 59 :: ys).dropWhile p = xs.dropWhile p ++ 59 :: ys := by
  induction xs with
  | nil => simp [sep]
  | cons c cs ih =>
    cases h : p c <;> simp [h,ih.1,ih.2]

private theorem strip_sep (xs ys : Cells) : strip (xs ++ 59 :: ys) = strip xs ++ 59 :: ys :=
  (stop_at space rfl xs ys).2

/-- The actual name scanner sees the rest of the script after `;`, not
just the one semicolon used by `readUses` to check an isolated command. -/
private theorem read_more (ok : readName (xs ++ [59]) 59 = some (n,[])) (ys : Cells) :
    readName (xs ++ 59 :: ys) 59 = some (n,ys) := by
  unfold readName at ok ⊢
  simp only [strip_sep,(stop_at identChar rfl (strip xs) []).1,
    (stop_at identChar rfl (strip xs) []).2,(stop_at identChar rfl (strip xs) ys).1,
    (stop_at identChar rfl (strip xs) ys).2] at ok ⊢
  cases h : strip ((strip xs).dropWhile identChar) with
  | nil =>
    rw [h] at ok
    simp only [List.nil_append] at ok ⊢
    split at ok <;> try contradiction
    cases ok
    rw [ite_eq_left (by assumption)]
  | cons c cs =>
    rw [h] at ok
    simp only [List.cons_append] at ok
    split at ok <;> simp_all

private theorem joined (part : Cells) (ne : parts ≠ []) :
    join (part :: parts) = part ++ 59 :: join parts := by
  unfold join
  rw [List.intercalate_cons_of_ne_nil ne,List.append_assoc]; rfl

private theorem before_sep (ys : Cells) (h : HasUse (xs ++ 59 :: ys)) : HasUse xs := by
  obtain ⟨c,rest,eq,small⟩ := h
  match xs with
  | [] | [_] | [_,_] => simp at eq
  | [_,_,_] => simp at eq; omega
  | a :: b :: d :: e :: tail =>
    simp only [List.cons_append,List.cons.injEq] at eq
    exact ⟨c,tail,by simp [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1],small⟩

theorem last_command (ne : ¬((strip part).isEmpty && parts.isEmpty) = true)
    (notUse : ¬(token (strip part) = ascii "use" ∧ (strip part).length > 3)) :
    strip (join (part :: parts)) = join (strip part :: parts) ∧
    join (strip part :: parts) ≠ [] ∧ ¬HasUse (join (strip part :: parts)) := by
  have miss := mt use_iff.mp notUse
  by_cases empty : parts = []
  · subst parts
    unfold join
    rw [List.intercalate_singleton,List.intercalate_singleton]
    exact ⟨rfl,by simpa using ne,miss⟩
  rw [joined _ empty,joined _ empty,strip_sep]
  exact ⟨rfl,by simp,fun h => miss (before_sep _ h)⟩

theorem use_command (key : token (strip part) = ascii "use") (len : (strip part).length > 3)
    (parsed : readName ((strip part).drop 3 ++ [59]) 59 = some (n,[])) (ne : parts ≠ []) :
    ∃ c rest, strip (join (part :: parts)) = 117 :: 115 :: 101 :: c :: rest ∧ c ≤ 32 ∧
      readName (c :: rest) 59 = some (n,join parts) := by
  obtain ⟨c,cs,eq,small⟩ := use_iff.mpr ⟨key,len⟩
  rw [joined _ ne,strip_sep,eq]
  rw [eq] at parsed
  exact ⟨c,cs ++ 59 :: join parts,rfl,small,read_more (xs := c :: cs) parsed _⟩

end FormLang.Stage2.ModuleGuest.Expansion
