import FormLang.Stage2.AffineParserGuestRun
import FormLang.Stage1.Run

/-! Invariants of the scratch table of `[start,stop)` pairs. A pointer is
not trusted just because the guest loaded it. Both words are written by the
scanner, and the pointed-to token is a nonempty slice of the input. -/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource SelfHost SelfHost.Stage1

abbrev Mem := Nat → Nat

/-- Every punctuation byte occupies a whole token. This matters because
three tests in the guest inspect only the first pointed-to character. -/
structure Located (m : Mem) (p : Nat) (w : Token) : Prop where
  table : p + 1 < 2097152
  low : 524289 ≤ m p
  high : m p + w.length ≤ 1200000
  stop : m (p+1) = m p + w.length
  data : At m (m p) w
  ne : w ≠ []
  shape : Plain w ∨ ∃ c, Mark c ∧ w = [c]

def Rows (m : Mem) (p : Nat) : List Token → Prop
  | [] => True
  | w :: ws => Located m p w ∧ Rows m (p+2) ws

variable {m u : Mem} {a b n k p : Nat} {w : Token} {ws vs : List Token}

theorem Located.frame (h : Located m p w) (eq : ∀ i < max 1200000 (p+2), u i = m i) :
    Located u p w := by
  have same := eq p (by omega)
  refine ⟨h.table, by rw [same]; exact h.low, by rw [same]; exact h.high,
    by rw [eq (p+1) (by omega),same]; exact h.stop, ?_, h.ne, h.shape⟩
  rw [same]
  exact At_frame h.data fun i _ hi => eq i (by have := h.high; omega)

theorem Located.nonspace (h : Located m p w) {i : Nat} (lt : i < w.length) :
    ¬Space (m (m p+i)) := by
  rw [h.data i lt]
  rcases h.shape with plain | ⟨c,mark,rfl⟩
  · exact (plain _ (List.getElem_mem lt)).1
  · have : [c][i] = c := List.mem_singleton.mp (List.getElem_mem lt)
    rw [this]
    unfold Space Mark at *
    omega

theorem Located.mark (h : Located m p w) {c : Nat} (punct : Mark c) :
    m (m p) = c ↔ w = [c] := by
  constructor
  · intro e
    have inside : c ∈ w := by
      have lt : 0 < w.length := List.length_pos_iff.mpr h.ne
      rw [← e,show m (m p) = w[0] from h.data 0 lt]
      exact List.getElem_mem _
    rcases h.shape with plain | ⟨_,_,rfl⟩
    · exact ((plain _ inside).2 punct).elim
    · rw [List.mem_singleton.mp inside]
  · rintro rfl
    exact (At_cons.mp h.data).1

theorem Rows.append : Rows m p (ws ++ vs) ↔ Rows m p ws ∧ Rows m (p + 2*ws.length) vs := by
  induction ws generalizing p with
  | nil => simp [Rows]
  | cons w ws ih =>
    rw [List.cons_append, Rows, ih, Rows, List.length_cons,
      show p + 2 + 2*ws.length = p + 2*(ws.length+1) by omega, and_assoc]

theorem Rows.frame (h : Rows m p ws) (eq : ∀ i < max 1200000 (p+2*ws.length), u i = m i) :
    Rows u p ws := by
  induction ws generalizing p with
  | nil => trivial
  | cons w ws ih =>
    rw [List.length_cons] at eq
    exact ⟨h.1.frame (fun i hi => eq i (by omega)), ih h.2 (fun i hi => eq i (by omega))⟩

theorem Rows.saved (h : Rows m p ws) (eq : ∀ i < 2097152, u i = m i) : Rows u p ws := by
  induction ws generalizing p with
  | nil => trivial
  | cons w ws ih =>
    have := h.1.table
    exact ⟨h.1.frame (fun i hi => eq i (by omega)), ih h.2⟩

theorem Rows.first (h : Rows m p ws) (ne : 0 < ws.length) : ¬Space (m (m p)) := by
  cases ws with
  | nil => contradiction
  | cons w ws => exact h.1.nonspace (List.length_pos_iff.mpr h.1.ne)

theorem Rows.last (h : Rows m p ws) (ne : 0 < ws.length) :
    ¬Space (m (m (p + 2*ws.length - 1) - 1)) := by
  induction ws generalizing p with
  | nil => contradiction
  | cons w ws ih =>
    by_cases more : 0 < ws.length
    · rw [List.length_cons, show p + 2*(ws.length+1) - 1 = p+2 + 2*ws.length - 1 by omega]
      exact ih h.2 more
    · have pos := List.length_pos_iff.mpr h.1.ne
      rw [List.length_cons, show p + 2*(ws.length+1) - 1 = p+1 by omega, h.1.stop,
        show m p + w.length - 1 = m p + (w.length - 1) by omega]
      exact h.1.nonspace (by omega)

/-- A segment of the scan, including its two exposed edges. The converse
edge facts follow from `Rows.first` and `Rows.last`, even if the bytes
before or after the payload happen to spell well-formed tokens. -/
structure Tracks (m : Mem) (a n p : Nat) (ws : List Token) : Prop where
  len : ws.length ≤ n
  rows : Rows m p ws
  front : 0 < n → ¬Space (m a) → 0 < ws.length ∧ m p = a
  back : 0 < n → ¬Space (m (a+n-1)) → 0 < ws.length ∧ m (p+2*ws.length-1) = a+n

theorem Tracks.empty : Tracks m a 0 p [] := ⟨by decide,trivial,by simp,by simp⟩

theorem Tracks.space (sp : Space (m a)) : Tracks m a 1 p [] :=
  ⟨by decide,trivial,fun _ h => (h sp).elim,fun _ h => (h sp).elim⟩

theorem Tracks.one (h : Located m p w) (eq : m p = a) : Tracks m a w.length p [w] := by
  refine ⟨List.length_pos_iff.mpr h.ne,⟨h,trivial⟩,fun _ _ => ⟨Nat.zero_lt_succ _,eq⟩,
    fun _ _ => ⟨Nat.zero_lt_succ _,?_⟩⟩
  change m (p+1) = _
  rw [h.stop, eq]

theorem Tracks.frame (h : Tracks m a n p ws) (below : a+n ≤ p)
    (eq : ∀ i < max 1200000 (p+2*ws.length), u i = m i) : Tracks u a n p ws := by
  refine ⟨h.len,h.rows.frame eq,?_,?_⟩
  · intro pos ns
    rw [eq a (by omega)] at ns
    obtain ⟨len,loc⟩ := h.front pos ns
    exact ⟨len,(eq p (by omega)).trans loc⟩
  · intro pos ns
    rw [eq (a+n-1) (by omega)] at ns
    obtain ⟨len,loc⟩ := h.back pos ns
    exact ⟨len,(eq _ (by omega)).trans loc⟩

theorem Tracks.append (x : Tracks m a n p ws) (y : Tracks m (a+n) k (p+2*ws.length) vs) :
    Tracks m a (n+k) p (ws ++ vs) := by
  have := x.len
  have := y.len
  refine ⟨by rw [List.length_append]; omega, Rows.append.mpr ⟨x.rows,y.rows⟩,?_,?_⟩
  · intro pos ns
    rw [List.length_append]
    by_cases nonempty : 0 < n
    · obtain ⟨len,loc⟩ := x.front nonempty ns
      exact ⟨by omega,loc⟩
    · have n0 : n = 0 := by omega
      rw [n0, Nat.add_zero,show ws.length = 0 by omega] at y
      obtain ⟨len,loc⟩ := y.front (by omega) ns
      exact ⟨by omega,loc⟩
  · intro pos ns
    rw [List.length_append,← Nat.add_assoc a n k]
    rw [← Nat.add_assoc] at ns
    by_cases nonempty : 0 < k
    · obtain ⟨len,loc⟩ := y.back nonempty ns
      rw [show p+2*(ws.length+vs.length)-1 = p+2*ws.length+2*vs.length-1 by omega]
      exact ⟨by omega,loc⟩
    · rw [show k = 0 by omega,Nat.add_zero] at ns ⊢
      rw [show vs.length = 0 by omega, Nat.add_zero]
      exact x.back (by omega) ns

theorem Tracks.trim {text : List Nat} (h : Tracks m a text.length p ws)
    (data : At m a text) (ne : 0 < ws.length) :
    (m p = a ∧ m (p+2*ws.length-1) = a+text.length) ↔
      ¬Space (text.headD 32) ∧ ¬Space (text.getLastD 32) := by
  have pos : 0 < text.length := Nat.lt_of_lt_of_le ne h.len
  have head : text.headD 32 = m a := by
    cases text with
    | nil => contradiction
    | cons => exact (At_cons.mp data).1.symm
  have last : text.getLastD 32 = m (a+text.length-1) := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos pos),
      Option.getD_some, List.getLast_eq_getElem,
      show a+text.length-1 = a+(text.length-1) by omega, data _ (by omega)]
  rw [head,last]
  constructor
  · rintro ⟨first,stop⟩
    rw [← first, ← show m (p+2*ws.length-1) = m p + text.length by rw [first,stop]]
    exact ⟨h.rows.first ne,h.rows.last ne⟩
  · rintro ⟨front,back⟩
    exact ⟨(h.front pos front).2,(h.back pos back).2⟩

end FormLang.Stage2.AffineParserGuest
