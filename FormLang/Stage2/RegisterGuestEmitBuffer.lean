import FormLang.Stage2.RegisterGuestEmitText

/-! A writer for the guest's bounded output region. A full buffer is not
itself an error. The next attempted separator or digit halts, with exactly
the fitting prefix in memory and no write to the cell at `start`. -/
namespace FormLang.Stage2.RegisterGuest.Emit
open SelfHost SelfHost.Stage1

variable {p q r : Cursor} {s t u : St} {xs ys : List Nat} {P Q : St → Prop}

def free (s : St) := s.regs R.start - s.regs R.cursor

/-- The register and RAM frame shared by every number and every row. -/
structure Wrote (s : St) (xs : List Nat) (t : St) : Prop where
  pc : t.regs R.pc = s.regs R.pc
  start : t.regs R.start = s.regs R.start
  cursor : t.regs R.cursor = s.regs R.cursor + (xs.take (free s)).length
  bytes : At t.mem (s.regs R.cursor) (xs.take (free s))
  same : ∀ i, i < s.regs R.cursor ∨ t.regs R.cursor ≤ i → t.mem i = s.mem i

namespace Wrote

theorem nil (pc : t.regs R.pc = s.regs R.pc) (start : t.regs R.start = s.regs R.start)
    (cursor : t.regs R.cursor = s.regs R.cursor) (mem : t.mem = s.mem) : Wrote s [] t :=
  ⟨pc,start,by simpa using cursor,by simp,fun i _ => congrFun mem i⟩

theorem full (none : free s = 0) : Wrote s xs s := by
  exact ⟨rfl,rfl,by simp [none],by simp [none],fun _ _ => rfl⟩

theorem one {ch : Nat} (room : s.regs R.cursor < s.regs R.start)
    (pc : t.regs R.pc = s.regs R.pc) (start : t.regs R.start = s.regs R.start)
    (cursor : t.regs R.cursor = s.regs R.cursor + 1)
    (mem : t.mem = Isa.upd s.mem (s.regs R.cursor) ch) : Wrote s [ch] t := by
  have take : [ch].take (free s) = [ch] := List.take_of_length_le (by
    rw [List.length_singleton,free]; omega)
  refine ⟨pc,start,by rw [take]; exact cursor,?_,?_⟩
  · rw [take,mem,At_cons]; simp
  · intro i away
    rw [mem,Isa.upd,ite_eq_right (by omega)]

theorem left (out : Wrote s xs t) : free t = free s - xs.length := by
  rw [free,out.start,out.cursor,List.length_take,free]; omega

theorem trans (a : Wrote s xs t) (b : Wrote t ys u) : Wrote s (xs ++ ys) u := by
  refine ⟨b.pc.trans a.pc,b.start.trans a.start,?_,?_,?_⟩
  · rw [b.cursor,a.cursor,List.take_append,← a.left,List.length_append,Nat.add_assoc]
  · rw [List.take_append,← a.left,At_append,← a.cursor]
    exact ⟨At_frame a.bytes (fun i _ hi => b.same i (.inl (by rwa [a.cursor]))),b.bytes⟩
  · intro i away
    have lo := a.cursor
    have hi := b.cursor
    exact (b.same i (by omega)).trans (a.same i (by omega))

theorem extend (out : Wrote s xs t) (full : free s ≤ xs.length) : Wrote s (xs ++ ys) t := by
  refine ⟨out.pc,out.start,?_,?_,out.same⟩ <;> rw [List.take_append_of_le_length full]
  · exact out.cursor
  · exact out.bytes

end Wrote

/-- If all bytes fit, reach the continuation with its postcondition.
Otherwise reach the real `halt` cursor, not the continuation. -/
inductive Print (p : Cursor) (s : St) (xs : List Nat) (q : Cursor) (P : St → Prop) : Prop where
  | done (t : St) (fit : xs.length ≤ free s) (run : Run p s q t) (out : Wrote s xs t) (post : P t)
  | full (t : St) (over : free s < xs.length) (run : Run p s B.halt t) (out : Wrote s xs t)

namespace Print

theorem bind (a : Print p s xs q P)
    (b : ∀ t, Wrote s xs t → P t → Print q t ys r Q) : Print p s (xs ++ ys) r Q := by
  cases a with
  | full t over run out =>
    exact .full t (by rw [List.length_append]; omega) run (out.extend (Nat.le_of_lt over))
  | done t fit run out post =>
    cases b t out post with
    | done u ok path more last =>
      rw [out.left] at ok
      exact .done u (by rw [List.length_append]; omega) (run.trans path) (out.trans more) last
    | full u over path more =>
      rw [out.left] at over
      exact .full u (by rw [List.length_append]; omega) (run.trans path) (out.trans more)

theorem before (run : Run p s q t) (frame : Wrote s [] t) (a : Print q t xs r P) :
    Print p s xs r P := by
  have eq : free t = free s := frame.left
  cases a with
  | done u fit path out post => exact .done u (eq ▸ fit) (run.trans path) (frame.trans out) post
  | full u over path out => exact .full u (eq ▸ over) (run.trans path) (frame.trans out)

theorem after (a : Print p s xs q P)
    (step : ∀ t, Wrote s xs t → P t → ∃ u, Run q t r u ∧ Wrote t [] u ∧ Q u) :
    Print p s xs r Q := by
  rw [← List.append_nil xs]
  apply a.bind
  intro t out post
  obtain ⟨u,run,frame,last⟩ := step t out post
  exact .done u (Nat.zero_le _) run frame last

end Print
end FormLang.Stage2.RegisterGuest.Emit
