/-!
# Channel composition

A *channel* is a deterministic machine whose operations each belong to one tenant.
Noninterference of a channel (`NIw`) is relative to a trace predicate `W` and an
initial-state predicate `I`.

* `sum_ni`: the **interleaved (sum) composition** of two channels with disjoint
  state, where each operation goes to one channel, is noninterfering if both are.
* `prod_ni`: the **synchronous (product) composition**, where each operation drives
  both channels at once (for example one instruction touching the cache and the BTB),
  is noninterfering if both are, provided paired operations have the same owner.

Both lemmas are purely about observations, so they apply to channels whose NI was
proved by any method, including the Link2 kernel refinement.
-/

namespace FormLang.Tenancy.Compose

structure Chan (Tn : Type) where
  Op : Type
  St : Type
  Out : Type
  owner : Op → Tn
  step : Op → St → St × Out

variable {Tn : Type} [DecidableEq Tn]

namespace Chan
variable (C : Chan Tn)

def obs (u : Tn) : List C.Op → C.St → List C.Out
  | [], _ => []
  | o :: t, s => (if C.owner o = u then [(C.step o s).2] else []) ++ obs u t (C.step o s).1

def purge (u : Tn) (t : List C.Op) : List C.Op := t.filter (fun o => decide (C.owner o = u))

def NIw (W : List C.Op → Prop) (I : C.St → Prop) : Prop :=
  ∀ u t s, W t → I s → C.obs u t s = C.obs u (C.purge u t) s

end Chan

/-! ## Sum (interleaved) composition -/

def sum (C D : Chan Tn) : Chan Tn where
  Op := C.Op ⊕ D.Op
  St := C.St × D.St
  Out := C.Out ⊕ D.Out
  owner := Sum.elim C.owner D.owner
  step o s := match o with
    | .inl a => (((C.step a s.1).1, s.2), .inl (C.step a s.1).2)
    | .inr b => ((s.1, (D.step b s.2).1), .inr (D.step b s.2).2)

@[simp] theorem sum_step_inl (C D : Chan Tn) (a : C.Op) (s : C.St) (s' : D.St) :
    (sum C D).step (.inl a) (s, s') = (((C.step a s).1, s'), .inl (C.step a s).2) := rfl
@[simp] theorem sum_step_inr (C D : Chan Tn) (b : D.Op) (s : C.St) (s' : D.St) :
    (sum C D).step (.inr b) (s, s') = ((s, (D.step b s').1), .inr (D.step b s').2) := rfl
@[simp] theorem sum_owner_inl (C D : Chan Tn) (a : C.Op) : (sum C D).owner (.inl a) = C.owner a := rfl
@[simp] theorem sum_owner_inr (C D : Chan Tn) (b : D.Op) : (sum C D).owner (.inr b) = D.owner b := rfl

def lefts {A B : Type} : List (A ⊕ B) → List A
  | [] => [] | .inl a :: t => a :: lefts t | .inr _ :: t => lefts t
def rights {A B : Type} : List (A ⊕ B) → List B
  | [] => [] | .inl _ :: t => rights t | .inr b :: t => b :: rights t

/-- Which channel each of `u`'s operations went to. -/
def pattern (C D : Chan Tn) (u : Tn) : List (C.Op ⊕ D.Op) → List Bool
  | [] => []
  | .inl a :: t => (if C.owner a = u then [true] else []) ++ pattern C D u t
  | .inr b :: t => (if D.owner b = u then [false] else []) ++ pattern C D u t

def merge {A B : Type} : List Bool → List A → List B → List (A ⊕ B)
  | true :: p, a :: as, bs => .inl a :: merge p as bs
  | false :: p, as, b :: bs => .inr b :: merge p as bs
  | _, _, _ => []

theorem sum_obs (C D : Chan Tn) (u : Tn) : ∀ (t : List (C.Op ⊕ D.Op)) (s : C.St) (s' : D.St),
    (sum C D).obs u t (s, s') = merge (pattern C D u t) (C.obs u (lefts t) s) (D.obs u (rights t) s')
  | [], _, _ => by simp [Chan.obs, pattern, lefts, rights]; rfl
  | .inl a :: t, s, s' => by
    have ih := sum_obs C D u t (C.step a s).1 s'
    by_cases h : C.owner a = u
    · simp only [Chan.obs, sum_step_inl, sum_owner_inl, h, ↓reduceIte, pattern, lefts, ih]; rfl
    · simp only [Chan.obs, sum_step_inl, sum_owner_inl, h, ↓reduceIte, List.nil_append, pattern, lefts, rights]
      exact ih
  | .inr b :: t, s, s' => by
    have ih := sum_obs C D u t s (D.step b s').1
    by_cases h : D.owner b = u
    · simp only [Chan.obs, sum_step_inr, sum_owner_inr, h, ↓reduceIte, pattern, rights, ih]; rfl
    · simp only [Chan.obs, sum_step_inr, sum_owner_inr, h, ↓reduceIte, List.nil_append, pattern, lefts, rights]
      exact ih

theorem sum_purge (C D : Chan Tn) (u : Tn) : ∀ t : List (C.Op ⊕ D.Op),
    pattern C D u ((sum C D).purge u t) = pattern C D u t ∧
    lefts ((sum C D).purge u t) = C.purge u (lefts t) ∧
    rights ((sum C D).purge u t) = D.purge u (rights t)
  | [] => ⟨rfl, rfl, rfl⟩
  | .inl a :: t => by
    obtain ⟨h1, h2, h3⟩ := sum_purge C D u t
    by_cases h : C.owner a = u <;>
      simp_all [Chan.purge, sum, pattern, lefts, rights, List.filter_cons]
  | .inr b :: t => by
    obtain ⟨h1, h2, h3⟩ := sum_purge C D u t
    by_cases h : D.owner b = u <;>
      simp_all [Chan.purge, sum, pattern, lefts, rights, List.filter_cons]

/-- **Sum composition preserves noninterference.** -/
theorem sum_ni (C D : Chan Tn) (WC : List C.Op → Prop) (IC : C.St → Prop)
    (WD : List D.Op → Prop) (ID : D.St → Prop) (hC : C.NIw WC IC) (hD : D.NIw WD ID) :
    (sum C D).NIw (fun t => WC (lefts t) ∧ WD (rights t)) (fun s => IC s.1 ∧ ID s.2) := by
  intro u t s hw hi
  obtain ⟨s1, s2⟩ := s
  obtain ⟨p1, p2, p3⟩ := sum_purge C D u t
  refine (sum_obs C D u t s1 s2).trans (Eq.trans ?_ (sum_obs C D u _ s1 s2).symm)
  rw [p1, p2, p3, hC u _ s1 hw.1 hi.1, hD u _ s2 hw.2 hi.2]

/-! ## Product (synchronous) composition -/

def prod (C D : Chan Tn) : Chan Tn where
  Op := C.Op × D.Op
  St := C.St × D.St
  Out := C.Out × D.Out
  owner o := C.owner o.1
  step o s := (((C.step o.1 s.1).1, (D.step o.2 s.2).1), ((C.step o.1 s.1).2, (D.step o.2 s.2).2))

def Agree (C D : Chan Tn) (t : List (C.Op × D.Op)) : Prop := ∀ o ∈ t, C.owner o.1 = D.owner o.2

theorem prod_obs (C D : Chan Tn) (u : Tn) : ∀ (t : List (C.Op × D.Op)) (s : C.St) (s' : D.St),
    Agree C D t → (prod C D).obs u t (s, s') = List.zip (C.obs u (t.map Prod.fst) s) (D.obs u (t.map Prod.snd) s')
  | [], _, _, _ => rfl
  | (a, b) :: t, s, s', h => by
    have ha : C.owner a = D.owner b := h _ List.mem_cons_self
    have ih := prod_obs C D u t (C.step a s).1 (D.step b s').1 (fun o ho => h o (List.mem_cons_of_mem _ ho))
    by_cases e : C.owner a = u
    · have e' : D.owner b = u := ha ▸ e
      have eo : (prod C D).owner (a, b) = u := e
      simp only [Chan.obs, eo, e, e', ↓reduceIte, List.map_cons, List.singleton_append, List.zip_cons_cons]
      exact congrArg _ ih
    · have e' : ¬ D.owner b = u := ha ▸ e
      simp only [Chan.obs, prod, e, e', ↓reduceIte, List.nil_append, List.map_cons]
      exact ih

theorem prod_purge (C D : Chan Tn) (u : Tn) : ∀ t : List (C.Op × D.Op), Agree C D t →
    ((prod C D).purge u t).map Prod.fst = C.purge u (t.map Prod.fst) ∧
    ((prod C D).purge u t).map Prod.snd = D.purge u (t.map Prod.snd)
  | [], _ => ⟨rfl, rfl⟩
  | (a, b) :: t, h => by
    have ha : C.owner a = D.owner b := h _ List.mem_cons_self
    obtain ⟨h1, h2⟩ := prod_purge C D u t (fun o ho => h o (List.mem_cons_of_mem _ ho))
    by_cases e : C.owner a = u
    · have e' : D.owner b = u := ha ▸ e
      simp_all [Chan.purge, prod, List.filter_cons]
    · have e' : ¬ D.owner b = u := ha ▸ e
      simp_all [Chan.purge, prod, List.filter_cons]

theorem agree_purge (C D : Chan Tn) (u : Tn) (t : List (C.Op × D.Op)) (h : Agree C D t) :
    Agree C D ((prod C D).purge u t) := fun o ho => h o ((List.mem_filter.1 ho).1)

/-- **Product composition preserves noninterference** (paired operations agree on
the owner). -/
theorem prod_ni (C D : Chan Tn) (WC : List C.Op → Prop) (IC : C.St → Prop)
    (WD : List D.Op → Prop) (ID : D.St → Prop) (hC : C.NIw WC IC) (hD : D.NIw WD ID) :
    (prod C D).NIw (fun t => Agree C D t ∧ WC (t.map Prod.fst) ∧ WD (t.map Prod.snd))
      (fun s => IC s.1 ∧ ID s.2) := by
  intro u t s hw hi
  obtain ⟨s1, s2⟩ := s
  obtain ⟨p1, p2⟩ := prod_purge C D u t hw.1
  rw [prod_obs C D u t s1 s2 hw.1, prod_obs C D u _ s1 s2 (agree_purge C D u t hw.1), p1, p2,
    hC u _ s1 hw.2.1 hi.1, hD u _ s2 hw.2.2 hi.2]

/-! ## Projections: the composed NI implies each component's NI -/

@[simp] theorem lefts_map_inl {A B : Type} (t : List A) : lefts (t.map (Sum.inl : A → A ⊕ B)) = t := by
  induction t <;> simp_all [lefts]
@[simp] theorem rights_map_inl {A B : Type} (t : List A) : rights (t.map (Sum.inl : A → A ⊕ B)) = [] := by
  induction t <;> simp_all [rights]
@[simp] theorem lefts_map_inr {A B : Type} (t : List B) : lefts (t.map (Sum.inr : B → A ⊕ B)) = [] := by
  induction t <;> simp_all [lefts]
@[simp] theorem rights_map_inr {A B : Type} (t : List B) : rights (t.map (Sum.inr : B → A ⊕ B)) = t := by
  induction t <;> simp_all [rights]

theorem sum_obs_inl (C D : Chan Tn) (u : Tn) : ∀ (t : List C.Op) (s : C.St) (s' : D.St),
    (sum C D).obs u (t.map Sum.inl) (s, s') = (C.obs u t s).map Sum.inl
  | [], _, _ => rfl
  | a :: t, s, s' => by
    have ih := sum_obs_inl C D u t (C.step a s).1 s'
    have e : (sum C D).obs u (Sum.inl a :: t.map Sum.inl) (s, s') = (if C.owner a = u then
        [((sum C D).step (.inl a) (s, s')).2] else []) ++ (sum C D).obs u (t.map Sum.inl) ((C.step a s).1, s') := rfl
    show (sum C D).obs u (Sum.inl a :: t.map Sum.inl) (s, s') = _
    rw [e, ih]; by_cases h : C.owner a = u <;> simp [Chan.obs, h] <;> rfl

theorem sum_obs_inr (C D : Chan Tn) (u : Tn) : ∀ (t : List D.Op) (s : C.St) (s' : D.St),
    (sum C D).obs u (t.map Sum.inr) (s, s') = (D.obs u t s').map Sum.inr
  | [], _, _ => rfl
  | b :: t, s, s' => by
    have ih := sum_obs_inr C D u t s (D.step b s').1
    have e : (sum C D).obs u (Sum.inr b :: t.map Sum.inr) (s, s') = (if D.owner b = u then
        [((sum C D).step (.inr b) (s, s')).2] else []) ++ (sum C D).obs u (t.map Sum.inr) (s, (D.step b s').1) := rfl
    show (sum C D).obs u (Sum.inr b :: t.map Sum.inr) (s, s') = _
    rw [e, ih]; by_cases h : D.owner b = u <;> simp [Chan.obs, h] <;> rfl

theorem sum_purge_inl (C D : Chan Tn) (u : Tn) (t : List C.Op) :
    (sum C D).purge u (t.map Sum.inl) = (C.purge u t).map Sum.inl := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    show (sum C D).purge u (Sum.inl a :: t.map Sum.inl) = _
    have e : (sum C D).purge u (Sum.inl a :: t.map Sum.inl) =
        (if C.owner a = u then ([Sum.inl a] : List (sum C D).Op) else []) ++ (sum C D).purge u (t.map Sum.inl) := by
      by_cases h : C.owner a = u
      · rw [if_pos h]; exact List.filter_cons_of_pos (decide_eq_true (show (sum C D).owner (Sum.inl a) = u from h))
      · rw [if_neg h]; exact List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact (show ¬ (sum C D).owner (Sum.inl a) = u from h))
    rw [e, ih]; by_cases h : C.owner a = u <;> simp [Chan.purge, List.filter_cons, h] <;> rfl

theorem sum_purge_inr (C D : Chan Tn) (u : Tn) (t : List D.Op) :
    (sum C D).purge u (t.map Sum.inr) = (D.purge u t).map Sum.inr := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    show (sum C D).purge u (Sum.inr b :: t.map Sum.inr) = _
    have e : (sum C D).purge u (Sum.inr b :: t.map Sum.inr) =
        (if D.owner b = u then ([Sum.inr b] : List (sum C D).Op) else []) ++ (sum C D).purge u (t.map Sum.inr) := by
      by_cases h : D.owner b = u
      · rw [if_pos h]; exact List.filter_cons_of_pos (decide_eq_true (show (sum C D).owner (Sum.inr b) = u from h))
      · rw [if_neg h]; exact List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; exact (show ¬ (sum C D).owner (Sum.inr b) = u from h))
    rw [e, ih]; by_cases h : D.owner b = u <;> simp [Chan.purge, List.filter_cons, h] <;> rfl

theorem sum_ni_left (C D : Chan Tn) (W : List (sum C D).Op → Prop) (I : (sum C D).St → Prop)
    (h : (sum C D).NIw W I) (s' : D.St) :
    C.NIw (fun t => W (t.map Sum.inl)) (fun s => I (s, s')) := by
  intro u t s hw hi
  have e := h u _ (s, s') hw hi
  rw [sum_purge_inl] at e
  exact (List.map_inj_right (fun _ _ h => Sum.inl.inj h)).1
    ((sum_obs_inl C D u _ _ _).symm.trans (e.trans (sum_obs_inl C D u _ _ _)))

theorem sum_ni_right (C D : Chan Tn) (W : List (sum C D).Op → Prop) (I : (sum C D).St → Prop)
    (h : (sum C D).NIw W I) (s : C.St) :
    D.NIw (fun t => W (t.map Sum.inr)) (fun s' => I (s, s')) := by
  intro u t s' hw hi
  have e := h u _ (s, s') hw hi
  rw [sum_purge_inr] at e
  exact (List.map_inj_right (fun _ _ h => Sum.inr.inj h)).1
    ((sum_obs_inr C D u _ _ _).symm.trans (e.trans (sum_obs_inr C D u _ _ _)))

end FormLang.Tenancy.Compose
