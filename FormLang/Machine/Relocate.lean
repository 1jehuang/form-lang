import FormLang.Machine.Resolve

namespace FormLang.Machine.Relocate
open FormLang.Machine.Proc

/-- Pointwise correspondence with identical order and length. -/
inductive List.Forall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ R [] []
  | cons {a b as bs} : R a b → Forall₂ R as bs → Forall₂ R (a :: as) (b :: bs)

theorem resolve_ok {l b s} (h : resolve l b = .ok s) : Linked l b s := by
  unfold resolve at h
  cases e : b.line <;> simp only [e] at h
  case addr d g => cases a : named l.globals g <;> rw [a] at h <;> cases h
                   have ha := named_ok a
                   exact ⟨rfl, by rw [e]; exact ⟨_, ha, rfl⟩⟩
  case jump n =>
    unfold Layout.label at h
    cases a : l.labels.lookup (b.owner,n) <;> rw [a] at h <;> cases h
    exact ⟨rfl, by rw [e]; exact ⟨_, a, rfl⟩⟩
  case branch c x y n =>
    unfold Layout.label at h
    cases a : l.labels.lookup (b.owner,n) <;> rw [a] at h <;> cases h
    exact ⟨rfl, by rw [e]; exact ⟨_, a, rfl⟩⟩
  case call n vs post =>
    unfold Layout.function at h
    cases a : named l.names n with
    | error => rw [a] at h; cases h
    | ok v =>
      obtain ⟨k,p⟩ := v
      by_cases hk : k = vs.length
      · subst k
        simp [a, bind, Except.bind, pure, Except.pure] at h
        subst s
        exact ⟨rfl, by rw [e]; exact ⟨_, named_ok a, rfl⟩⟩
      · simp [a, hk, bind, Except.bind, throw] at h
  all_goals cases h
  exact ⟨rfl, by rw [e]⟩

theorem blocks_ok {l bs ss} (h : blocks l bs = .ok ss) : List.Forall₂ (Linked l) bs ss := by
  unfold blocks at h
  induction bs generalizing ss with
  | nil => cases h; exact .nil
  | cons b bs ih =>
    rw [List.mapM_cons] at h
    cases a : resolve l b <;> rw [a] at h
    · cases h
    cases t : bs.mapM (resolve l) <;> rw [t] at h <;> cases h
    exact .cons (resolve_ok a) (ih t)

theorem blocks_mem {l bs ss s} (h : blocks l bs = .ok ss) (hs : s ∈ ss) :
    ∃ b ∈ bs, Linked l b s := by
  have rel := blocks_ok h
  clear h
  induction rel with
  | nil => cases hs
  | cons head _ ih =>
    rcases List.mem_cons.mp hs with rfl | ht
    · exact ⟨_, List.mem_cons_self, head⟩
    obtain ⟨b, hb, link⟩ := ih ht
    exact ⟨b, List.mem_cons_of_mem _ hb, link⟩

end FormLang.Machine.Relocate
