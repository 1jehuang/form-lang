import FormLang.Stage2.ImportsGuestLineRow

/-!
# The copy loop and its write frame

Each segment writes consecutively from the previous output cursor. This
includes the zero-length segment when a separator is suppressed. Segment
composition protects both the already emitted prefix and the unread input.
-/
namespace FormLang.Stage2.ImportsGuest.Line
open ProofJobs SelfHost SelfHost.Stage1

variable {s t u : St} {xs ys : Cells} {c : Nat}

structure Wrote (s t : St) (xs : Cells) : Prop extends Frame s t where
  out : t.regs R.out = s.regs R.out + xs.length
  text : At t.mem (s.regs R.out) xs
  same : ∀ i, i < s.regs R.out ∨ t.regs R.out ≤ i → t.mem i = s.mem i

theorem Wrote.empty (st : Stable s t) : Wrote s t [] :=
  ⟨st.toFrame, st.out, At_nil _ _, fun i _ => congrFun st.mem i⟩

theorem Wrote.one (f : Frame s t) (mem : t.mem = Isa.upd s.mem (s.regs R.out) c)
    (out : t.regs R.out = s.regs R.out + 1) : Wrote s t [c] := by
  refine ⟨f, out, At_cons.mpr ⟨?_, At_nil _ _⟩, ?_⟩
  · rw [mem]; simp [Isa.upd]
  · intro i outside
    rw [mem]; exact ite_eq_right (by omega)

theorem Wrote.append (a : Wrote s t xs) (b : Wrote t u ys) : Wrote s u (xs ++ ys) := by
  have left := a.out
  have right := b.out
  refine ⟨a.toFrame.trans b.toFrame, by rw [List.length_append, right, left, Nat.add_assoc],
    At_append.mpr ⟨At_frame a.text ?_, by rw [← left]; exact b.text⟩, ?_⟩
  · intro i _ hi; exact b.same i (.inl (by rwa [left]))
  · intro i outside
    exact (b.same i (by omega)).trans (a.same i (by omega))

theorem Wrote.keep {ptr : Nat} (w : Wrote s t xs) (h : At s.mem ptr ys)
    (lo : t.regs R.out ≤ ptr) : At t.mem ptr ys :=
  At_frame h (fun i h₁ _ => w.same i (.inr (Nat.le_trans lo h₁)))

namespace Copy

private def single (s : St) (c : Nat) : St :=
  setReg (setReg (store s (s.regs R.out) c) R.out (s.regs R.out + 1)) R.start (s.regs R.start + 1)

private theorem transfer (hd : s.mem (s.regs R.start) = c) :
    Run B.copy_line s (B.copy_line.drop 3) (single s c) := by
  subst c; exact Run.store (Run.assign (Run.assign Run.refl))

private theorem one (s : St) (c : Nat) : Wrote s (single s c) [c] :=
  Wrote.one ⟨rfl,rfl,rfl,rfl,rfl⟩ rfl rfl

private theorem loop (data : At s.mem (s.regs R.start) xs) (ne : xs ≠ [])
    (stop : s.regs R.stop = s.regs R.start + xs.length)
    (room : s.regs R.out + xs.length ≤ s.regs R.start) :
    ∃ t, Run B.copy_line s B.next_line t ∧ Wrote s t xs ∧
      t.regs R.p = s.regs R.p ∧ t.regs R.pending = s.regs R.pending := by
  induction xs generalizing s with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨hd, tl⟩ := At_cons.mp data
    rw [List.length_cons] at stop room
    by_cases empty : xs = []
    · subst xs
      have done : ¬ s.regs R.start + 1 < s.regs R.stop := by simp [stop]
      exact ⟨single s x, (transfer hd).trans (Run.no (decide_eq_false done)
        (Run.jump (l := .next_line) Run.refl)), one s x, rfl, rfl⟩
    · have len := List.length_pos_iff.mpr empty
      have live : s.regs R.start + 1 < s.regs R.stop := by omega
      have tail : At (single s x).mem (s.regs R.start + 1) xs :=
        (one s x).keep tl (by change s.regs R.out + 1 ≤ _; omega)
      obtain ⟨t, path, w, p, pending⟩ := ih (s := single s x) tail empty
        (by change s.regs R.stop = s.regs R.start + 1 + xs.length; omega)
        (by change s.regs R.out + 1 + xs.length ≤ s.regs R.start + 1; omega)
      exact ⟨t, (transfer hd).trans (Run.yes (l := .copy_line) (decide_eq_true live) path),
        (one s x).append w, p, pending⟩

/-- `copy` latches the kind of this row before any byte of it is emitted. -/
theorem run (data : At s.mem (s.regs R.start) xs) (ne : xs ≠ [])
    (stop : s.regs R.stop = s.regs R.start + xs.length)
    (room : s.regs R.out + xs.length ≤ s.regs R.start) :
    ∃ t, Run B.copy s B.next_line t ∧ Wrote s t xs ∧
      t.regs R.p = s.regs R.p ∧ t.regs R.pending = s.regs R.kind := by
  let a := setReg s R.pending (s.regs R.kind)
  obtain ⟨t, path, w, p, pending⟩ := loop (s := a) data ne stop room
  have f : Frame s a := ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨t, Run.assign (Run.label path), ⟨f.trans w.toFrame, w.out, w.text, w.same⟩, p, pending⟩

end Copy
end FormLang.Stage2.ImportsGuest.Line
