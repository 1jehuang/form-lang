import FormLang.Stage2.RegisterGuestPassState

/-! Execute both name-list loops. The positive theorem consumes the
    entire given row. The negative theorem stops on the first bad token,
    without assuming any layout of the arbitrary rest of the tape. -/
namespace FormLang.Stage2.RegisterGuest.Pass
open NamedParse (Names Token)
open NamedControl (erase MarkedRow)

def Rejected (p : Cursor) (s : St) : Prop :=
  ∃ t, Run p s B.halt t ∧ t.mem 524285 = 0 ∧ t.mem 524287 = 0

theorem Rejected.prepend {p q : Cursor} {s t : St} (bad : Rejected q t) (pre : Run p s q t) :
    Rejected p s := by
  obtain ⟨u, run, a, b⟩ := bad
  exact ⟨u, pre.trans run, a, b⟩

variable {d : Dict} {vec : Bool} {base xs ys : Names} {ts rest : MarkedRow} {s : St}

theorem read_list (h : Loop d vec base xs (ts ++ lf :: rest) s)
    (spell : erase ts = ys.map Token.name) (ok : Valid vec base (xs ++ ys)) :
    ∃ u, Run (start vec) s (finish vec) u ∧ Loop d vec base (xs ++ ys) (lf :: rest) u := by
  induction ts generalizing xs ys s with
  | nil =>
    have empty : ys = [] := by simpa [erase] using spell.symm
    subst ys
    rw [List.append_nil]
    exact h.exit
  | cons t ts ih =>
    have clean := ok.clean spell
    cases ys with
    | nil => simp [erase] at spell
    | cons x ys =>
      change t.1 :: erase ts = Token.name x :: ys.map Token.name at spell
      obtain ⟨name, tail⟩ := List.cons.inj spell
      rw [← List.singleton_append (x := x) (l := ys), ← List.append_assoc] at ok ⊢
      rw [List.cons_append] at h
      have lex : Lexeme t.1 := clean _ (by simp [erase])
      have pass := (h.guard lex).2.mpr ⟨x, name, ok.initial⟩
      obtain ⟨u, run, step⟩ := h.advance pass name ok.initial
      obtain ⟨v, more, last⟩ := ih step tail ok
      exact ⟨v, run.trans more, last⟩

theorem bad_list (h : Loop d vec base xs (ts ++ lf :: rest) s) (clean : Clean ts)
    (bad : ¬∃ ys, erase ts = ys.map Token.name ∧ Valid vec base (xs ++ ys)) :
    Rejected (start vec) s := by
  induction ts generalizing xs s with
  | nil => exact False.elim (bad ⟨[], rfl, by rw [List.append_nil]; exact h.valid⟩)
  | cons t ts ih =>
    rw [List.cons_append] at h
    change ∀ u ∈ t.1 :: erase ts, Lexeme u at clean
    obtain ⟨lex, tail⟩ := List.forall_mem_cons.mp clean
    obtain ⟨notLine, guard⟩ := h.guard lex
    by_cases pass : Guard vec s
    · obtain ⟨x, name, ok⟩ := guard.mp pass
      obtain ⟨u, run, step⟩ := h.advance pass name ok
      refine Rejected.prepend (ih step tail ?_) run
      rintro ⟨ys, spell, valid⟩
      refine bad ⟨x :: ys, ?_, ?_⟩
      · change t.1 :: erase ts = Token.name x :: ys.map Token.name
        rw [name, spell]
      · rw [← List.singleton_append (x := x) (l := ys), ← List.append_assoc]; exact valid
    · exact ⟨_, bad_run notLine pass, h.fields.split, h.fields.total⟩

end FormLang.Stage2.RegisterGuest.Pass
