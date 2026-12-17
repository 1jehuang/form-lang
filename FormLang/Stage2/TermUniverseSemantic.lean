import FormLang.Stage2.TermUniverseSizes

/-!
# A cumulative hierarchy of semantic presentations

Outcomes in the bottom level are just the two proof-irrelevant types.
A dependent table all of whose outputs are unrestricted is reduced to
one of those types. A single empty fiber gives the other. This reduction
is independent of the chosen level, even for vacuous families. All other
tables keep their domain and their complete sequence of semantic fibers.
-/
namespace FormLang.Stage2.TermKernel.Sizes

universe u
variable {V : Type u} (H : Sizes V)

def void := H.object (H.tag 0) (fun _ => False)
def unit := H.object (H.tag 1) (fun v => v = H.tag 0)
def sort (n : Nat) (X : V → Prop) := H.object (H.tag (n+2)) X

noncomputable def arrow (a : V) (b : V → V) :=
  H.object (H.pair a (H.table (H.elems a) b)) (H.maps a b)

noncomputable def pi (a : V) (b : V → V) : V := by
  classical
  exact if ∀ x, H.elems a x → b x = H.unit then H.unit
    else if ∃ x, H.elems a x ∧ b x = H.void then H.void else H.arrow a b

inductive Layer (n : Nat) (X : V → Prop) : V → Prop where
  | prior {a} : X a → Layer n X a
  | sort : Layer n X (H.sort n X)
  | pi {a b} : Layer n X a → (∀ x, H.elems a x → Layer n X (b x)) → Layer n X (H.pi a b)

def level : Nat → V → Prop
  | 0 => fun a => a = H.void ∨ a = H.unit
  | n+1 => H.Layer n (level n)

def univ (n : Nat) := H.sort n (H.level n)

def Bounded (i : Nat) (a : V) : Prop := H.low i a ∧ H.small i (H.elems a)

variable {H} {a c x v w : V} {b d : V → V} {i j n : Nat} {X : V → Prop}

theorem Bounded.raise (h : H.Bounded i a) : H.Bounded (i+1) a :=
  ⟨H.low_raise h.1, H.small_raise h.2⟩

theorem bounded_object (l : H.low i a) (s : H.small i X) : H.Bounded i (H.object a X) :=
  ⟨H.low_pair l (H.low_pack s), by rw [elems_object s]; exact s⟩

theorem small_void (H : Sizes V) (i : Nat) : H.small i (fun _ => False) :=
  H.small_sub (H.small_single (H.low_tag i 0)) (fun _ h => False.elim h)

theorem bounded_void (H : Sizes V) (i : Nat) : H.Bounded i H.void :=
  bounded_object (H.low_tag i 0) (H.small_void i)

theorem bounded_unit (H : Sizes V) (i : Nat) : H.Bounded i H.unit :=
  bounded_object (H.low_tag i 1) (H.small_single (H.low_tag i 0))

theorem elems_void (H : Sizes V) : H.elems H.void = fun _ => False :=
  elems_object (H.small_void 0)

theorem elems_unit (H : Sizes V) : H.elems H.unit = fun v => v = H.tag 0 :=
  elems_object (H.small_single (H.low_tag 0 0))

theorem void_ne_unit (H : Sizes V) : H.void ≠ H.unit := fun e =>
  Nat.zero_ne_one (H.tag_inj (H.pair_inj e).1)

theorem bounded_arrow (dom : H.Bounded i a) (fam : ∀ x, H.elems a x → H.Bounded i (b x)) :
    H.Bounded i (H.arrow a b) :=
  bounded_object (H.low_pair dom.1 (low_table dom.2 (fun x hx => (fam x hx).1)))
    (small_maps dom.2 (fun x hx => (fam x hx).2))

theorem bounded_pi (dom : H.Bounded i a) (fam : ∀ x, H.elems a x → H.Bounded i (b x)) :
    H.Bounded i (H.pi a b) := by
  unfold pi
  split
  · exact H.bounded_unit i
  split
  · exact H.bounded_void i
  · exact bounded_arrow dom fam

theorem level_bounded (h : H.level i a) : H.Bounded i a := by
  induction i generalizing a with
  | zero =>
    rcases h with rfl | rfl
    · exact H.bounded_void 0
    · exact H.bounded_unit 0
  | succ n ih =>
    change H.Layer n (H.level n) a at h
    induction h with
    | prior h => exact (ih h).raise
    | sort => exact bounded_object (H.low_tag _ _) (H.small_sub (H.small_levels n) (fun _ h => (ih h).1))
    | pi _ _ l r => exact bounded_pi l r

theorem elems_univ (H : Sizes V) (n : Nat) : H.elems (H.univ n) = H.level n :=
  elems_object (H.small_sub (H.small_levels n) (fun _ h => (level_bounded h).1))

theorem level_raise (h : H.level i a) (le : i ≤ j) : H.level j a := by
  induction le with
  | refl => exact h
  | step _ ih => exact Layer.prior ih

theorem level_univ (H : Sizes V) (n : Nat) : H.level (n+1) (H.univ n) := Layer.sort

theorem pi_unit (all : ∀ x, H.elems a x → b x = H.unit) : H.pi a b = H.unit := by
  rw [pi, ite_eq_left all]

theorem pi_void (bad : ∃ x, H.elems a x ∧ b x = H.void) : H.pi a b = H.void := by
  have no : ¬ ∀ x, H.elems a x → b x = H.unit := by
    obtain ⟨x, hx, e⟩ := bad
    exact fun yes => H.void_ne_unit (e.symm.trans (yes x hx))
  simp [pi, no, bad]

theorem pi_zero (fam : ∀ x, H.elems a x → H.level 0 (b x)) : H.level 0 (H.pi a b) := by
  by_cases bad : ∃ x, H.elems a x ∧ b x = H.void
  · exact Or.inl (pi_void bad)
  · exact Or.inr (pi_unit fun x hx => Or.resolve_left (fam x hx) (fun e => bad ⟨x, hx, e⟩))

/-- In particular this imposes no bound on the domain when the target
is a proposition. -/
theorem level_pi (dom : H.level i a) (fam : ∀ x, H.elems a x → H.level j (b x)) :
    H.level (if j = 0 then 0 else max i j) (H.pi a b) := by
  split
  · subst j; exact pi_zero fam
  · obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (show max i j ≠ 0 by omega)
    rw [e]
    exact Layer.pi (level_raise dom (show i ≤ n+1 by omega))
      (fun x hx => level_raise (fam x hx) (show j ≤ n+1 by omega))

end FormLang.Stage2.TermKernel.Sizes
