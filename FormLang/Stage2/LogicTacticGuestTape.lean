import FormLang.Stage2.LogicTacticGuestArgs

/-! Invert the actual lexer words. Unused punctuation and the special
bad-numeral token 127 are allowed on entry. Neither can discharge any
of the consumer's tests for a name, a number, a separator or the end. -/
namespace FormLang.Stage2.LogicParserGuest.Tactics
open LogicSource (Bytes Token)
open SelfHost SelfHost.Stage1

variable {m m' initial : Nat → Nat} {addr : Bytes → Nat} {i stop : Nat}
  {x : Raw} {xs : List Raw} {w : Bytes} {n : Nat}

private theorem raw_pos (h : x.Valid addr) : 0 < x.word addr := by
  cases x with
  | bad => exact h.1
  | good t =>
    cases t with
    | name => exact Nat.pos_of_ne_zero h
    | _ => simp [Raw.word]

private theorem raw_semi (h : x.Valid addr) (d : Dictionary initial addr)
    (eq : x.word addr = 59) : x = .good .semi := by
  cases x with
  | bad v =>
    change v = 59 at eq
    subst v
    have impossible : LogicSource.punctuation 59 = none := h.2.2.2
    contradiction
  | good t =>
    cases t with
    | name w =>
      have := (d.bounds (w := w) h).1
      change addr w = 59 at eq
      omega
    | number n => change n + 128 = 59 at eq; omega
    | semi => rfl
    | _ => simp [Raw.word] at eq

private theorem raw_name (h : x.Valid addr) (ge : 3000000 ≤ x.word addr) :
    ∃ w, x = .good (.name w) := by
  cases x with
  | bad v =>
    have : v < 128 := h.2.1
    change 3000000 ≤ v at ge
    omega
  | good t =>
    cases t with
    | name => exact ⟨_, rfl⟩
    | number n => change n < 100000 at h; change 3000000 ≤ n + 128 at ge; omega
    | _ => simp [Raw.word] at ge

private theorem raw_number (h : x.Valid addr) (d : Dictionary initial addr)
    (range : Number (x.word addr)) : ∃ n, x = .good (.number n) := by
  cases x with
  | bad v => exact False.elim ((Nat.not_le.mpr h.2.1) range.1)
  | good t =>
    cases t with
    | name w => exact False.elim ((Nat.not_le.mpr range.2) (d.bounds (w := w) h).1)
    | number => exact ⟨_, rfl⟩
    | _ => simp [Number, Raw.word] at range

/-- The represented suffix includes a terminator exactly at `stop`. -/
structure Tape (m : Nat → Nat) (addr : Bytes → Nat) (i stop : Nat) (xs : List Raw) : Prop where
  cells : At m i (xs.map (Raw.word addr) ++ [0])
  valid : ∀ x ∈ xs, x.Valid addr
  lo : 2600000 ≤ i
  hi : stop < 3000000
  endAt : i + xs.length = stop

namespace Tape

theorem head (h : Tape m addr i stop (x :: xs)) : m i = x.word addr :=
  (At_cons.mp (show At m i (x.word addr :: _) from h.cells)).1

theorem tail (h : Tape m addr i stop (x :: xs)) : Tape m addr (i+1) stop xs := by
  have := h.endAt
  rw [List.length_cons] at this
  exact ⟨(At_cons.mp (show At m i (x.word addr :: _) from h.cells)).2,
    fun y hy => h.valid y (.tail _ hy), Nat.le_succ_of_le h.lo, h.hi, by omega⟩

theorem live (h : Tape m addr i stop (.good (.name w) :: xs)) : addr w ≠ 0 :=
  h.valid _ (.head _)

theorem bound (h : Tape m addr i stop (.good (.name w) :: xs)) (d : Dictionary initial addr) :
    3000000 ≤ m i := h.head.symm ▸ (d.bounds h.live).1

theorem numeral (h : Tape m addr i stop (.good (.number n) :: xs)) : Number (m i) := by
  have size : n < 100000 := h.valid _ (.head _)
  rw [h.head]
  change 128 ≤ n + 128 ∧ n + 128 < 3000000
  omega

theorem number_value (h : Tape m addr i stop (.good (.number n) :: xs)) : m i - 128 = n := by
  rw [h.head]
  exact Nat.add_sub_cancel _ _

theorem zero (h : Tape m addr i stop []) : m i = 0 :=
  (At_cons.mp (show At m i [0] from h.cells)).1

theorem ended (h : Tape m addr i stop xs) (eq : m i = 0) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => exact False.elim ((Nat.ne_of_gt (raw_pos (h.valid _ (.head _))))
      (h.head.symm.trans eq))

theorem semi (h : Tape m addr i stop xs) (d : Dictionary initial addr) (eq : m i = 59) :
    ∃ rest, xs = .good .semi :: rest := by
  cases xs with
  | nil => rw [h.zero] at eq; contradiction
  | cons x xs =>
    have := raw_semi (h.valid _ (.head _)) d (h.head.symm.trans eq)
    exact ⟨xs, by rw [this]⟩

theorem name (h : Tape m addr i stop xs) (ge : 3000000 ≤ m i) :
    ∃ v rest, xs = .good (.name v) :: rest := by
  cases xs with
  | nil => rw [h.zero] at ge; omega
  | cons x xs =>
    rw [h.head] at ge
    obtain ⟨v, rfl⟩ := raw_name (h.valid _ (.head _)) ge
    exact ⟨v, xs, rfl⟩

theorem number (h : Tape m addr i stop xs) (d : Dictionary initial addr) (range : Number (m i)) :
    ∃ k rest, xs = .good (.number k) :: rest := by
  cases xs with
  | nil => rw [h.zero] at range; exact False.elim ((by decide : ¬ 128 ≤ 0) range.1)
  | cons x xs =>
    rw [h.head] at range
    obtain ⟨k, rfl⟩ := raw_number (h.valid _ (.head _)) d range
    exact ⟨k, xs, rfl⟩

theorem frame (h : Tape m addr i stop xs)
    (same : ∀ j, 2600000 ≤ j → j < 3000000 → m' j = m j) : Tape m' addr i stop xs := by
  refine {h with cells := At_frame h.cells ?_}
  intro j lo hi
  simp only [List.length_append, List.length_map, List.length_singleton] at hi
  have := h.hi
  have := h.endAt
  exact same j (Nat.le_trans h.lo lo) (by omega)

end Tape
end FormLang.Stage2.LogicParserGuest.Tactics
