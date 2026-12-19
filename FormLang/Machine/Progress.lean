import FormLang.Machine.Observable
import FormLang.Machine.Edges

namespace FormLang.Machine.Progress
open Proc Observable

private theorem supplied (rs : List Reg) (ws : List Word) (r : Reg)
    (m : r ∈ rs.take ws.length) : ∃ w, (rs.zip ws).lookup r = some w := by
  induction rs generalizing ws with
  | nil => simp at m
  | cons k rs ih =>
    cases ws with
    | nil => simp at m
    | cons w ws =>
      by_cases e : r = k
      · subst r; exact ⟨w, by simp⟩
      simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using ih ws (by simpa [e] using m)

variable {ss : List Site} {raw : List (Nat × Nat)} {s : Site} {x y : Out}

def RawEntry (raw : List (Nat × Nat)) (y : Out) : Prop :=
  ∃ n, (y.pc,n) ∈ raw ∧ n ≤ 6 ∧ ∀ r ∈ args.take n, ∃ w, y.outputs.lookup r = some w

theorem available (ok : Edges.accept ss raw = true) (m : s ∈ ss)
    (h : Step s x y) (direct : ∀ v, s.stmt ≠ .leave v) :
    RawEntry raw y ∨ ∃ t ∈ ss, y.pc = t.pc ∧ Visible t y := by
  have ev := h.2.2
  unfold Observable.eval at ev
  have post := Edges.closed ok m ev
  suffices RawEntry raw y ∨ (∃ t ∈ ss, y.pc = t.pc ∧ Visible t y) ∨
      Edges.Within ss s.owner y.pc false by
    rcases this with a | b | ⟨t,mt,_,p,ne,nc⟩
    · exact .inl a
    · exact .inr b
    right
    refine ⟨t,mt,p.symm,?_⟩
    have empty : needs t.stmt = [] := by
      cases e : t.stmt <;> try rfl
      · exact (ne _ _ e).elim
      · cases nc _ e
    simp [Visible,empty]
  cases e : s.stmt <;> simp only [Edges.Post,e] at post <;> try exact .inr (.inr post)
  case leave => exact (direct _ e).elim
  case call q vs =>
    have vis : ∀ r ∈ args.take vs.length, ∃ w, y.outputs.lookup r = some w := by
      rw [e] at ev
      cases Option.some.inj ev
      intro r hr
      exact supplied args (vs.map (Val.get x.frame)) r (by simpa using hr)
    rcases post.2.2.1 with ⟨t,mt,p,k,et⟩ | mr
    · exact .inr (.inl ⟨t,mt,p.symm,by simpa [Visible,et,needs] using vis⟩)
    exact .inl ⟨_,mr,post.2.1,vis⟩

variable {f : Proc.File} {base : Nat} {u : Nat × CPU}

def Outcome (f : Proc.File) (t : Site) (y : Out) (u : Nat × CPU) : Prop :=
  (∃ z v, Step t y z ∧ run (text f) t.cost u.1 u.2 = some v ∧ Agrees v z) ∨
  (Observable.eval t y = none ∧ run (text f) t.cost u.1 u.2 = none)

theorem outcome_of_visible (code : chain (text f) base ss = true) (a : Agrees u y)
    {t : Site} (mt : t ∈ ss) (p : y.pc = t.pc) (vis : Visible t y) : Outcome f t y u := by
  cases e : Observable.eval t y with
  | none => exact .inr ⟨e,(fault code mt a (a.1.trans p) vis).mpr e⟩
  | some z =>
    have step : Step t y z := ⟨p,vis,e⟩
    obtain ⟨v,r,b⟩ := single_step code mt a step
    exact .inl ⟨z,v,step,r,b⟩

theorem direct_progress (ok : Edges.accept ss raw = true) (m : s ∈ ss)
    (h : Step s x y) (direct : ∀ v, s.stmt ≠ .leave v)
    (code : chain (text f) base ss = true) (a : Agrees u x) :
    ∃ v, run (text f) s.cost u.1 u.2 = some v ∧ Agrees v y ∧
      (RawEntry raw y ∨ ∃ t ∈ ss, y.pc = t.pc ∧ Visible t y ∧ Outcome f t y v) := by
  obtain ⟨v,r,b⟩ := single_step code m a h
  refine ⟨v,r,b,?_⟩
  rcases available ok m h direct with rawEntry | ⟨t,mt,p,vis⟩
  · exact .inl rawEntry
  exact .inr ⟨t,mt,p,vis,outcome_of_visible code b mt p vis⟩

end FormLang.Machine.Progress
