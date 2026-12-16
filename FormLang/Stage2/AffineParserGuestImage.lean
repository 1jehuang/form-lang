import FormLang.Stage2.AffineParserGuestImageGuards

/-!
# Checking and copying the affine parser's submitted image

The copy invariant frames all memory below the output pointer. This protects
both the unread input and the earlier output, including when validation fails
partway through. No initialized registers, scratch or output are required.
-/
namespace FormLang.Stage2.AffineParserGuest
open AffineSource AffineCheck SelfHost SelfHost.Stage1

namespace Image

def Canonical (xs : List Nat) : Prop :=
  ∃ code : List Op, xs = Isa.assemble (code.map Op.instr)

private theorem cons_iff {o d a b : Nat} {xs : List Nat} :
    Canonical (o :: d :: a :: b :: xs) ↔
      (∃ op : Op, [o, d, a, b] = Isa.encode op.instr) ∧ Canonical xs := by
  constructor
  · rintro ⟨_ | ⟨op, code⟩, eq⟩
    · contradiction
    · refine ⟨⟨op, ?_⟩, code, ?_⟩ <;> cases op <;> cases eq <;> rfl
  · rintro ⟨⟨op, head⟩, ⟨code, tail⟩⟩
    refine ⟨op :: code, ?_⟩
    change [o, d, a, b] ++ xs = Isa.encode op.instr ++ Isa.assemble (code.map Op.instr)
    rw [head, tail]

private def Kept (s t : St) : Prop := ∀ i, i < s.regs R.out → t.mem i = s.mem i

private structure Copied (s t : St) (xs : List Nat) : Prop where
  kept : Kept s t
  written : At t.mem (s.regs R.out) xs
  p : t.regs R.p = s.regs R.p + xs.length
  out : t.regs R.out = s.regs R.out + xs.length
  text : t.regs R.text = s.regs R.text
  count : t.regs R.count = s.regs R.count

private theorem Copied.keep {s t u : St} {xs : List Nat} (a : Copied s t xs) (b : Kept t u) :
    Kept s u := fun i hi => (b i (by rw [a.out]; omega)).trans (a.kept i hi)

private theorem Copied.append {s t u : St} {xs ys : List Nat}
    (a : Copied s t xs) (b : Copied t u ys) : Copied s u (xs ++ ys) := by
  refine ⟨a.keep b.kept, At_append.mpr ⟨?_, ?_⟩, ?_, ?_, b.text.trans a.text, b.count.trans a.count⟩
  · exact At_frame a.written fun i _ hi => b.kept i (a.out.symm ▸ hi)
  · rw [← a.out]; exact b.written
  · rw [b.p, a.p, List.length_append, Nat.add_assoc]
  · rw [b.out, a.out, List.length_append, Nat.add_assoc]

/-- Each load sees the input after *all* preceding stores in the same
iteration. Separation follows later from the image span bound. -/
private theorem copy_four {s : St} {o d a b : Nat}
    (input : At s.mem (s.regs R.p) [o, d, a, b]) (sep : s.regs R.p + 4 ≤ s.regs R.out) :
    ∃ t, Run B.copy s (if s.regs R.p + 4 < s.regs R.text then B.instruction else B.copied) t ∧
      Copied s t [o, d, a, b] := by
  let p := s.regs R.p
  let q := s.regs R.out
  let u := store s q o
  let v := store u (q + 1) d
  let w := store v (q + 2) a
  let t := setReg (setReg (store w (q + 3) b) R.out (q + 4)) R.p (p + 4)
  change p + 4 ≤ q at sep
  have i₁ : At u.mem p [o, d, a, b] := At_upd_out input (.inr sep)
  have i₂ : At v.mem p [o, d, a, b] := At_upd_out i₁ (.inr (show p + 4 ≤ q + 1 by omega))
  have i₃ : At w.mem p [o, d, a, b] := At_upd_out i₂ (.inr (show p + 4 ≤ q + 2 by omega))
  have r₀ : s.mem p = o := input 0 (by simp)
  have r₁ : u.mem (p + 1) = d := i₁ 1 (by simp)
  have r₂ : v.mem (p + 2) = a := i₂ 2 (by simp)
  have r₃ : w.mem (p + 3) = b := i₃ 3 (by simp)
  refine ⟨t, ?_, ⟨?_, ?_, rfl, rfl, rfl, rfl⟩⟩
  · refine .store ?_
    change Run _ (store s q (s.mem p)) _ _
    rw [r₀]
    refine .store ?_
    change Run _ (store u (q + 1) (u.mem (p + 1))) _ _
    rw [r₁]
    refine .store ?_
    change Run _ (store v (q + 2) (v.mem (p + 2))) _ _
    rw [r₂]
    refine .store ?_
    change Run _ (store w (q + 3) (w.mem (p + 3))) _ _
    rw [r₃]
    refine .assign (.assign ?_)
    split
    · rename_i more; exact .yes (decide_eq_true more) .refl
    · rename_i done; exact .no (decide_eq_false done) .refl
  · intro i hi
    change i < q at hi
    simp (disch := omega) only [t, w, v, u, setReg, store, upd_apply, ite_eq_right]
  · exact At_snoc (At_snoc (At_snoc (At_snoc (At_nil s.mem q) o) d) a) b

private theorem four {xs : List Nat} (len : 4 ≤ xs.length) :
    ∃ o d a b rest, xs = o :: d :: a :: b :: rest := by
  match xs with
  | o :: d :: a :: b :: rest => exact ⟨o, d, a, b, rest, rfl⟩
  | [] | [_] | [_, _] | [_, _, _] => simp at len

private theorem copy_loop (n : Nat) {s : St} {xs : List Nat}
    (pos : 0 < xs.length) (len : xs.length = 4 * n) (words : ∀ x ∈ xs, x < 2^64)
    (input : At s.mem (s.regs R.p) xs) (stop : s.regs R.p + xs.length = s.regs R.text)
    (sep : s.regs R.text ≤ s.regs R.out) :
    (¬Canonical xs ∧ ∃ t, Run B.instruction s B.halt t ∧ Kept s t) ∨
    (Canonical xs ∧ ∃ t, Run B.instruction s B.copied t ∧ Copied s t xs) := by
  induction n generalizing s xs with
  | zero => omega
  | succ n ih =>
    obtain ⟨o, d, a, b, rest, rfl⟩ := four (xs := xs) (by omega)
    change At _ _ ([o, d, a, b] ++ rest) at input
    obtain ⟨head, tail⟩ := At_append.mp input
    simp only [List.length_cons] at len stop
    rw [cons_iff]
    rcases instruction_run head (words a (by simp)) with ⟨halt, bad⟩ | ⟨pass, ok⟩
    · exact .inl ⟨fun h => bad h.1, s, halt, fun _ _ => rfl⟩
    obtain ⟨u, step, wrote⟩ := copy_four head (by omega)
    by_cases empty : rest = []
    · subst rest
      rw [ite_eq_right (by simp at stop; omega)] at step
      exact .inr ⟨⟨ok, ⟨[], rfl⟩⟩, u, pass.trans step, wrote⟩
    have more := List.length_pos_iff.mpr empty
    rw [ite_eq_left (by omega)] at step
    have next : At u.mem (u.regs R.p) rest := by
      rw [wrote.p]
      apply At_frame tail
      intro i _ hi
      change i < s.regs R.p + 4 + rest.length at hi
      exact wrote.kept i (by omega)
    have endAt : u.regs R.p + rest.length = u.regs R.text := by
      rw [wrote.p, wrote.text]; simp only [List.length_cons, List.length_nil]; omega
    have apart : u.regs R.text ≤ u.regs R.out := by rw [wrote.text, wrote.out]; omega
    rcases ih more (by omega) (fun x hx => words x (by simp [hx])) next endAt apart with
      ⟨bad, t, halt, kept⟩ | ⟨valid, t, done, copied⟩
    · exact .inl ⟨fun h => bad h.2, t, pass.trans (step.trans halt), wrote.keep kept⟩
    · exact .inr ⟨⟨ok, valid⟩, t, pass.trans (step.trans done), wrote.append copied⟩

/-- The whole gap before the first output word is untouched, including the
length header, original image, and any following staged text. -/
structure Ready (s t : St) (image : List Nat) : Prop where
  zero : t.mem 524287 = 0
  diagnostic : t.mem 524286 = 1
  kept : ∀ i, 524288 ≤ i → i < 2097155 → t.mem i = s.mem i
  copied : At t.mem 2097155 image
  text : t.regs R.text = 524289 + image.length
  p : t.regs R.p = t.regs R.text
  start : t.regs R.start = t.regs R.text
  first : t.regs R.first = 1200000
  tok : t.regs R.tok = 1200000
  out : t.regs R.out = 2097155 + image.length
  count : t.regs R.count = image.length / 4

/-- The image-only result requires no text or terminator. Bad lengths have
priority over bad instructions. A rejected image has no bounded canonical
representation, and a passed image is copied word for word. -/
theorem prefix_run {s : St} {image : List Nat} (words : ∀ x ∈ image, x < 2^64)
    (input : At s.mem 524288 (image.length :: image)) :
    (Error s (if Span image then 4 else 5) ∧ ¬(Span image ∧ Canonical image)) ∨
    (Span image ∧ Canonical image ∧ ∃ t, Run B.entry s B.scan t ∧ Ready s t image) := by
  obtain ⟨header, bytes⟩ := At_cons.mp input
  rcases span_run header with ⟨failure, bad⟩ |
    ⟨span, u, init, zero, diag, kept, p, out, text, count⟩
  · rw [ite_eq_right bad]
    exact .inl ⟨failure, fun h => bad h.1⟩
  have src : At u.mem (u.regs R.p) image := by
    rw [p]
    exact At_frame bytes fun i lo _ => kept i (by omega)
  have size := span.2.1
  have multiple := span.2.2
  rcases copy_loop (image.length / 4) span.1 (by omega) words src (by omega) (by omega) with
    ⟨bad, v, halt, frame⟩ | ⟨valid, v, loop, copied⟩
  · rw [ite_eq_left span]
    exact .inl ⟨⟨v, init.trans halt, (frame _ (by omega)).trans zero,
      (frame _ (by omega)).trans diag⟩, fun h => bad h.2⟩
  let t := setReg (setReg (setReg (store v 524286 1) R.first 1200000) R.tok 1200000)
    R.start (v.regs R.p)
  have finish : Run B.copied v B.scan t := .store (.assign (.assign (.assign (.label .refl))))
  have ptr : v.regs R.p = v.regs R.text := by rw [copied.p, copied.text, p, text]
  have written : At v.mem 2097155 image := by rw [← out]; exact copied.written
  refine .inr ⟨span, valid, t, init.trans (loop.trans finish),
    (copied.kept 524287 (by omega)).trans zero, rfl, ?_,
    At_upd_out written (.inl (by decide)), copied.text.trans text, ptr, ptr, rfl, rfl,
    copied.out.trans (congrArg (· + image.length) out), copied.count.trans count⟩
  intro i lo hi
  change Isa.upd v.mem 524286 1 i = s.mem i
  rw [upd_apply, ite_eq_right (by omega), copied.kept _ (by omega), kept _ lo]

end Image

/-- Entry through the start of tokenization. On failure the actual guest
halts with no publication and *no* bounded canonical code fits this image.
On success the NUL-terminated suffix is still present at the exact cursor.
The literal word bound reflects RV64 staging, not an extra guest guard. -/
theorem image_run {s : St} {image text : List Nat} (words : ∀ x ∈ image, x < 2^64)
    (len : text.length ≤ 131072)
    (input : At s.mem 524288 (image.length :: (image ++ (text ++ [0])))) :
    (Rejected B.entry s ∧ ¬∃ code : List Op, 0 < code.length ∧ code.length ≤ 131072 ∧
      image = Isa.assemble (code.map Op.instr)) ∨
    ∃ t, ∃ code : List Op, Run B.entry s B.scan t ∧ 0 < code.length ∧ code.length ≤ 131072 ∧
      image = Isa.assemble (code.map Op.instr) ∧ t.mem 524287 = 0 ∧ At t.mem 2097155 image ∧
      At t.mem (524289 + image.length) (text ++ [0]) ∧ t.regs R.text = 524289 + image.length ∧
      t.regs R.p = t.regs R.text ∧ t.regs R.start = t.regs R.text ∧ t.regs R.first = 1200000 ∧
      t.regs R.tok = 1200000 ∧ t.regs R.out = 2097155 + image.length ∧ t.regs R.count = code.length := by
  obtain ⟨header, body⟩ := At_cons.mp input
  obtain ⟨bytes, suffix⟩ := At_append.mp body
  rcases Image.prefix_run (s := s) words (At_cons.mpr ⟨header, bytes⟩) with
    ⟨⟨t, halt, zero, _⟩, bad⟩ | ⟨span, ⟨code, img⟩, t, run, ready⟩
  · refine .inl ⟨⟨t, halt, zero⟩, ?_⟩
    rintro ⟨code, pos, cap, img⟩
    refine bad ⟨?_, code, img⟩
    rw [Span, img, Isa.assemble_length, List.length_map]
    omega
  have size := span.2.1
  have pos := span.1
  have count : image.length = 4 * code.length := by rw [img, Isa.assemble_length, List.length_map]
  refine .inr ⟨t, code, run, by omega, by omega, img, ready.zero, ready.copied, ?_, ready.text,
    ready.p, ready.start, ready.first, ready.tok, ready.out, ready.count.trans (by omega)⟩
  apply At_frame suffix
  intro i lo hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  exact ready.kept i (by omega) (by omega)

end FormLang.Stage2.AffineParserGuest
