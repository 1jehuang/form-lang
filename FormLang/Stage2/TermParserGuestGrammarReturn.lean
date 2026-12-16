import FormLang.Stage2.TermParserGuestGrammarFrame

/-!
Decode returns by cancelling the guards and the actual stack pop. `Result`
contains a derivation and the exact emitted words. The recursive hypothesis
`TermsAt` is indexed only by the number of *physical* continuations. Chained
binders re-enter `domain` with the tag of a synthetic keyword.
-/
namespace FormLang.Stage2.TermParserGuest.Grammar
open TermSource

structure Returned (c : Context) (ks : Stack) (l : Scope) (ws : Bytes) (ts : Tape)
    (e : Expr) (s u : St) : Prop where
  inv : Inv c ks l ws ts s
  ok : Success B.returned s u
  bound : s.regs R.n ≤ c.e.mode.limit
  peak : s.regs R.peak = e.depth
  depth : e.depth ≤ 128

def Result (c : Context) (ks : Stack) (l : Scope) (ws : Bytes) (ts : Tape) (goal : Goal)
    (u : St) := ∃ e tail xs t, Reads goal ts e tail ∧ Emits (TermQuote.expand c.e.snap) c.g l e xs ∧
    Returned c ks l (ws ++ xs) tail e t u

inductive Starts (c : Context) (ks : Stack) (l : Scope) (ws : Bytes) (s u : St) : Tape → Prop where
  | term {ts} : Inv c ks l ws ts s → Success B.term_start s u → Starts c ks l ws s u ts
  | domain {ts k b} : Inv c ks l ws ts s → Success B.domain s u →
      s.regs R.tag = closeOp k → sp ks ≤ 10516 → Starts c ks l ws s u (⟨.binder k,b⟩ :: ts)

def TermsAt (c : Context) (u : St) (d : Nat) := ∀ {ks : Stack} {l : Scope} {ws ts s},
  ks.length = d → l.length ≤ d → s.regs R.n ≤ allowance c.e.mode ks →
  Starts c ks l ws s u ts → Result c ks l ws ts .term u

variable {c : Context} {ks : Stack} {l : Scope} {ws : Bytes} {ts : Tape} {s u : St} {e : Expr}

theorem Starts.depth (h : Starts c ks l ws s u ts) : sp ks ≤ 10516 := by
  cases h with
  | term inv ok =>
    rw [← inv.stack]
    exact (shallow ok).1
  | domain _ _ _ depth => exact depth

theorem Inv.returned (h : Inv c ks l ws ts s) (ok : Success B.returned s u)
    (peak : s.regs R.peak = e.depth) : Returned c ks l ws ts e s u := by
  by_cases room : s.regs R.n > s.regs R.budget
  · exact False.elim ((ok.after (q := B.invalid) (.yes (decide_eq_true room) .refl)).invalid h.dirty)
  have bound := Nat.le_of_not_gt room
  rw [h.budget] at bound
  refine ⟨h,ok,bound,peak,?_⟩
  by_cases big : s.regs R.peak > 128
  · exact False.elim (ok.after (q := B.deep)
      (.no (decide_eq_false room) (.yes (decide_eq_true big) .refl))).deep
  · rw [← peak]; exact Nat.le_of_not_gt big

def dispatch (k : Nat) : Cursor :=
  if k = 5 then B.body_done else if k = 4 then B.paren_done else if k = 3 then B.domain_done else B.outer

private def restore (s : St) := setReg (pop s) R.tag (s.mem ((pop s).regs R.stack))

private theorem dispatch_run (s : St) (room : ¬s.regs R.n > s.regs R.budget)
    (shallow : ¬s.regs R.peak > 128) :
    Run B.returned s (dispatch ((restore s).regs R.tag)) (restore s) := by
  refine .no (decide_eq_false room) (.no (decide_eq_false shallow) (.assign (.assign ?_)))
  unfold dispatch
  split
  · exact .yes (decide_eq_true ‹_›) .refl
  rename_i body
  split
  · exact .no (decide_eq_false body) (.yes (decide_eq_true ‹_›) .refl)
  rename_i paren
  split
  · exact .no (decide_eq_false body) (.no (decide_eq_false paren) (.yes (decide_eq_true ‹_›) .refl))
  · exact .no (decide_eq_false body) (.no (decide_eq_false paren) (.no (decide_eq_false ‹_›) .refl))

theorem Returned.pop {k : Slot} (h : Returned c (k :: ks) l ws ts e s u) :
    ∃ t, Inv c ks l ws ts t ∧ Success (dispatch k.kind) t u ∧
      SlotAt t.mem (t.regs R.stack) k ∧ t.regs R.tag = k.kind ∧
      t.regs R.peak = e.depth ∧ t.regs R.n ≤ c.e.mode.limit := by
  obtain ⟨inv,slot⟩ := h.inv.pop
  have tag : (restore s).regs R.tag = k.kind := slot.kind
  have run := dispatch_run s (by rw [h.inv.budget]; exact Nat.not_lt.mpr h.bound)
    (by rw [h.peak]; exact Nat.not_lt.mpr h.depth)
  rw [tag] at run
  exact ⟨restore s,inv.same (by constructor <;> try constructor <;> rfl),h.ok.after run,
    slot,tag,h.peak,h.bound⟩

end FormLang.Stage2.TermParserGuest.Grammar
