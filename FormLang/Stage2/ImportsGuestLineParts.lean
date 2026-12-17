import FormLang.Stage2.ImportsGuestCuts

/-!
# Physical rows of the slot 9 input

Split the original bytes without normalizing the memory image. In particular,
CR LF consumes two rows and EOF after a nonempty row does not advance past NUL.
The stripped text is a contiguous slice, not merely a sublist of the row.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs ProofImports SelfHost SelfHost.Stage1

variable {src row rest xs ys : Cells} {b : Nat}

structure Row (src row rest : Cells) : Prop where
  unbroken : ∀ c ∈ row, c ≠ 10 ∧ c ≠ 13
  tail : (src = row ∧ rest = []) ∨ ∃ c, (c = 10 ∨ c = 13) ∧ src = row ++ c :: rest

theorem Row.get (src : Cells) : ∃ row rest, Row src row rest := by
  induction src with
  | nil => exact ⟨[], [], by simp, .inl ⟨rfl, rfl⟩⟩
  | cons c src ih =>
    by_cases br : c = 10 ∨ c = 13
    · exact ⟨[], src, by simp, .inr ⟨c, br, rfl⟩⟩
    obtain ⟨row, rest, h⟩ := ih
    refine ⟨c :: row, rest, List.forall_mem_cons.mpr ⟨not_or.mp br, h.unbroken⟩, ?_⟩
    rcases h.tail with ⟨rfl, rfl⟩ | ⟨d, hd, rfl⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨d, hd, rfl⟩

theorem Row.shorter (h : Row src row rest) (ne : src ≠ []) : rest.length < src.length := by
  rcases h.tail with ⟨rfl, rfl⟩ | ⟨c, _, rfl⟩
  · exact List.length_pos_iff.mpr ne
  · simp only [List.length_append, List.length_cons]; omega

theorem Row.bound (h : Row src row rest) : row.length + rest.length ≤ src.length := by
  rcases h.tail with ⟨rfl, rfl⟩ | ⟨c, _, rfl⟩ <;> simp

theorem Row.bytes (h : Row src row rest) (ok : Bytes src) : Bytes row ∧ Bytes rest := by
  rcases h.tail with ⟨rfl, rfl⟩ | ⟨c, _, rfl⟩
  · exact ⟨ok, by simp [Bytes]⟩
  · obtain ⟨head, tail⟩ := List.forall_mem_append.mp ok
    exact ⟨head, (List.forall_mem_cons.mp tail).2⟩

theorem Row.lines_eq (h : Row src row rest) :
    (lines src = [row] ∧ rest = []) ∨ lines src = row :: lines rest := by
  have eq : row.map (fun c => if c = 13 then 10 else c) = row :=
    (List.map_congr_left (g := id) (fun c hc => ite_eq_right (h.unbroken c hc).2)).trans
      (List.map_id _)
  have no : 10 ∉ row := fun h10 => (h.unbroken 10 h10).1 rfl
  rcases h.tail with ⟨rfl, rfl⟩ | ⟨c, hc, rfl⟩
  · exact .inl ⟨by rw [lines, eq, List.splitOn_eq_singleton no], rfl⟩
  · have br : (if c = 13 then 10 else c) = 10 := by split <;> omega
    exact .inr (by rw [lines, List.map_append, eq, List.map_cons, br,
      List.splitOn_append_cons_self_of_not_mem no]; rfl)

/-- The byte after a maximal prefix fails its predicate, if present. -/
theorem stopped {p : Nat → Bool} (h : xs.dropWhile p = b :: ys) : p b = false := by
  have := List.head?_dropWhile_not p xs
  rw [h] at this
  exact this

def clean (row : Cells) := row.takeWhile (· != 35)
def comment (row : Cells) := row.dropWhile (· != 35)
def leading (row : Cells) := (clean row).takeWhile white
def trailing (row : Cells) := (((clean row).dropWhile white).reverse.takeWhile white).reverse

theorem clean_split (row : Cells) : clean row ++ comment row = row := List.takeWhile_append_dropWhile

theorem comment_start (row : Cells) : comment row = [] ∨ ∃ cs, comment row = 35 :: cs := by
  cases h : comment row with
  | nil => exact .inl rfl
  | cons c cs =>
    have e : (c != 35) = false := stopped (p := (· != 35)) h
    have : c = 35 := by simpa using e
    exact .inr ⟨cs, by rw [this]⟩

theorem middle_split (row : Cells) :
    text row ++ trailing row = (clean row).dropWhile white := by
  unfold trailing text clean
  rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]

theorem trim_split (row : Cells) : leading row ++ (text row ++ trailing row) = clean row := by
  rw [middle_split, leading, List.takeWhile_append_dropWhile]

theorem leading_white (row : Cells) : ∀ c ∈ leading row, white c :=
  List.all_eq_true.mp List.all_takeWhile

theorem trailing_white (row : Cells) : ∀ c ∈ trailing row, white c :=
  fun c hc => List.all_eq_true.mp List.all_takeWhile c (List.mem_reverse.mp hc)

theorem text_first (h : text row = b :: xs) : white b = false := by
  have eq := (middle_split row).symm
  rw [h, List.cons_append] at eq
  exact stopped eq

theorem text_last (h : text row = xs ++ [b]) : white b = false := by
  have eq := congrArg List.reverse h
  unfold text at eq
  rw [List.reverse_reverse, List.reverse_append, List.reverse_singleton, List.cons_append,
    List.nil_append] at eq
  exact stopped eq

def key (t : Cells) := t.takeWhile (!white ·)
def gap (t : Cells) := (t.dropWhile (!white ·)).takeWhile white
def arg (t : Cells) := (t.dropWhile (!white ·)).dropWhile white

theorem words_split (t : Cells) : key t ++ (gap t ++ arg t) = t := by
  unfold key gap arg
  rw [List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]

theorem gap_white (t : Cells) : ∀ c ∈ gap t, white c :=
  List.all_eq_true.mp List.all_takeWhile

theorem gap_nonempty (h : arg xs ≠ []) : gap xs ≠ [] := by
  unfold arg at h
  unfold gap
  cases e : xs.dropWhile (!white ·) with
  | nil => simp [e] at h
  | cons c cs =>
    have yes : white c = true := by simpa using stopped e
    simp [yes]

theorem arg_first (h : arg xs = b :: ys) : white b = false := stopped h

end FormLang.Stage2.ImportsGuest.Line
