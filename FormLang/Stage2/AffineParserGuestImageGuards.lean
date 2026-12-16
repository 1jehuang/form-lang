import FormLang.Stage2.AffineParserGuestRun
import FormLang.Stage1.Run

/-!
# Image guards in `bootstrap/affine_source.form`

Run the actual named commands. The length check reads only the header, even
when the declared length is not a multiple of four. The instruction check
needs the input word bound for a literal, not an assumption that the opcode,
registers, or padding are valid.
-/
namespace FormLang.Stage2.AffineParserGuest.Image
open AffineSource AffineCheck SelfHost SelfHost.Stage1

/-- A diagnostic is independent of any partially copied output words. -/
def Error (s : St) (d : Nat) : Prop :=
  ∃ t, Run B.entry s B.halt t ∧ t.mem 524287 = 0 ∧ t.mem 524286 = d

private def advance (s : St) : St :=
  setReg (setReg s R.p (s.regs R.p + 4)) R.count (s.regs R.count + 1)

/-- The last increment reaches or overshoots `text`. Count it even on an
unaligned image, just as the post-tested loop does. -/
private theorem measure (s : St) (n : Nat)
    (lo : s.regs R.p + 4 * n < s.regs R.text)
    (hi : s.regs R.text ≤ s.regs R.p + 4 * (n + 1)) :
    ∃ t, Run B.measure s B.measured t ∧ t.mem = s.mem ∧
      t.regs R.p = s.regs R.p + 4 * (n + 1) ∧ t.regs R.text = s.regs R.text ∧
      t.regs R.count = s.regs R.count + (n + 1) := by
  induction n generalizing s with
  | zero =>
    exact ⟨advance s, .assign (.assign (.no (decide_eq_false (Nat.not_lt.mpr hi)) .refl)),
      rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have more : s.regs R.p + 4 < s.regs R.text := by omega
    have step : Run B.measure s B.measure (advance s) :=
      .assign (.assign (.yes (decide_eq_true more) .refl))
    obtain ⟨t, tail, mem, p, text, count⟩ := ih (advance s)
      (show s.regs R.p + 4 + 4 * n < s.regs R.text by omega)
      (show s.regs R.text ≤ s.regs R.p + 4 + 4 * (n + 1) by omega)
    change t.regs R.p = s.regs R.p + 4 + 4 * (n + 1) at p
    change t.regs R.count = s.regs R.count + 1 + (n + 1) at count
    exact ⟨t, step.trans tail, mem, by omega, text, by omega⟩

private def opened (s : St) : St :=
  setReg (store (store s 524287 0) 524286 5) R.words (s.mem 524288)

private def start (s : St) : St :=
  setReg (setReg (setReg (opened s) R.p 524289) R.text (524289 + s.mem 524288)) R.count 0

/-- No payload, scratch register or initialized output is assumed. The first
instruction can be reached only with a positive integral count. -/
theorem span_run {s : St} {image : List Nat} (header : s.mem 524288 = image.length) :
    (Error s 5 ∧ ¬Span image) ∨
    (Span image ∧ ∃ t, Run B.entry s B.instruction t ∧
      t.mem 524287 = 0 ∧ t.mem 524286 = 4 ∧ (∀ i, 524288 ≤ i → t.mem i = s.mem i) ∧
      t.regs R.p = 524289 ∧ t.regs R.out = 2097155 ∧
      t.regs R.text = 524289 + image.length ∧ t.regs R.count = image.length / 4) := by
  by_cases zero : s.mem 524288 = 0
  · exact .inl ⟨⟨opened s, .store (.store (.assign (.yes (decide_eq_true zero) .refl))),
      rfl, rfl⟩, fun h => by have := h.1; omega⟩
  by_cases big : s.mem 524288 > 524288
  · exact .inl ⟨⟨opened s, .store (.store (.assign (.no (decide_eq_false zero)
      (.yes (decide_eq_true big) .refl)))), rfl, rfl⟩, fun h => by have := h.2.1; omega⟩
  have init : Run B.entry s B.measure (start s) :=
    .store (.store (.assign (.no (decide_eq_false zero) (.no (decide_eq_false big)
      (.assign (.assign (.assign (.label .refl))))))))
  let n := (image.length - 1) / 4
  obtain ⟨u, loop, mem, p, text, count⟩ := measure (start s) n
    (show 524289 + 4 * n < 524289 + s.mem 524288 by unfold n; omega)
    (show 524289 + s.mem 524288 ≤ 524289 + 4 * (n + 1) by unfold n; omega)
  change u.regs R.p = 524289 + 4 * (n + 1) at p
  change u.regs R.text = 524289 + s.mem 524288 at text
  change u.regs R.count = 0 + (n + 1) at count
  have cleared : u.mem 524287 = 0 := by rw [mem]; rfl
  by_cases aligned : u.regs R.p = u.regs R.text
  · let t := setReg (setReg (store u 524286 4) R.p 524289) R.out 2097155
    have pass : Run B.measured u B.instruction t :=
      .no (decide_eq_false (fun ne => ne aligned)) (.store (.assign (.assign (.label .refl))))
    refine .inr ⟨⟨by omega, by omega, by omega⟩, t, init.trans (loop.trans pass),
      cleared, rfl, ?_, rfl, rfl, text.trans (congrArg (524289 + ·) header), ?_⟩
    · intro i hi
      change Isa.upd u.mem 524286 4 i = s.mem i
      rw [mem]
      simp only [start, opened, setReg, store, upd_apply, ite_eq_right (show i ≠ 524286 by omega),
        ite_eq_right (show i ≠ 524287 by omega)]
    · change u.regs R.count = image.length / 4
      omega
  · have bad : Run B.measured u B.halt u := .yes (decide_eq_true aligned) .refl
    refine .inl ⟨⟨u, init.trans (loop.trans bad), cleared, by rw [mem]; rfl⟩, ?_⟩
    intro h
    have := h.2.2
    unfold n at p
    omega

private def Allowed (o d a b : Nat) : Prop :=
  d < 27 ∧ ((o = 0 ∧ b = 0) ∨ (o = 1 ∧ a < 27 ∧ b < 27))

private theorem allowed_iff {o d a b : Nat} (word : a < 2^64) :
    Allowed o d a b ↔ ∃ op : Op, [o, d, a, b] = Isa.encode op.instr := by
  constructor
  · rintro ⟨hd, (⟨rfl, rfl⟩ | ⟨rfl, ha, hb⟩)⟩
    · exact ⟨.li ⟨d, hd⟩ (.ofNatLT a word), rfl⟩
    · exact ⟨.add ⟨d, hd⟩ ⟨a, ha⟩ ⟨b, hb⟩, rfl⟩
  · rintro ⟨op, eq⟩
    cases op with
    | li r v => cases eq; exact ⟨r.isLt, .inl ⟨rfl, rfl⟩⟩
    | add r x y => cases eq; exact ⟨r.isLt, .inr ⟨rfl, x.isLt, y.isLt⟩⟩

private theorem check (s : St) :
    let p := s.regs R.p
    let ok := Allowed (s.mem p) (s.mem (p + 1)) (s.mem (p + 2)) (s.mem (p + 3))
    (Run B.instruction s B.halt s ∧ ¬ok) ∨ (Run B.instruction s B.copy s ∧ ok) := by
  intro p ok
  by_cases hd : s.mem (p + 1) > 26
  · exact .inl ⟨.yes (decide_eq_true hd) .refl, by unfold ok Allowed; omega⟩
  by_cases load : s.mem p = 0
  · by_cases pad : s.mem (p + 3) ≠ 0
    · exact .inl ⟨.no (decide_eq_false hd) (.yes (decide_eq_true load)
        (.yes (decide_eq_true pad) .refl)), by unfold ok Allowed; omega⟩
    · exact .inr ⟨.no (decide_eq_false hd) (.yes (decide_eq_true load)
        (.no (decide_eq_false pad) (.label .refl))), by unfold ok Allowed; omega⟩
  by_cases tag : s.mem p ≠ 1
  · exact .inl ⟨.no (decide_eq_false hd) (.no (decide_eq_false load)
      (.yes (decide_eq_true tag) .refl)), by unfold ok Allowed; omega⟩
  by_cases ha : s.mem (p + 2) > 26
  · exact .inl ⟨.no (decide_eq_false hd) (.no (decide_eq_false load) (.no (decide_eq_false tag)
      (.yes (decide_eq_true ha) .refl))), by unfold ok Allowed; omega⟩
  by_cases hb : s.mem (p + 3) > 26
  · exact .inl ⟨.no (decide_eq_false hd) (.no (decide_eq_false load) (.no (decide_eq_false tag)
      (.no (decide_eq_false ha) (.yes (decide_eq_true hb) .refl)))), by unfold ok Allowed; omega⟩
  exact .inr ⟨.no (decide_eq_false hd) (.no (decide_eq_false load) (.no (decide_eq_false tag)
    (.no (decide_eq_false ha) (.no (decide_eq_false hb) (.jump .refl))))), by unfold ok Allowed; omega⟩

/-- All failure branches leave the state intact at `halt`. The good path
ends at the first store, with the same four words certified canonical. -/
theorem instruction_run {s : St} {o d a b : Nat}
    (input : At s.mem (s.regs R.p) [o, d, a, b]) (word : a < 2^64) :
    (Run B.instruction s B.halt s ∧ ¬∃ op : Op, [o, d, a, b] = Isa.encode op.instr) ∨
    (Run B.instruction s B.copy s ∧ ∃ op : Op, [o, d, a, b] = Isa.encode op.instr) := by
  rw [← allowed_iff word]
  simp only [At_cons] at input
  obtain ⟨rfl, rfl, rfl, rfl, _⟩ := input
  exact check s

end FormLang.Stage2.AffineParserGuest.Image
