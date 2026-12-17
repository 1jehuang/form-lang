import Init

/-!
# Enumerating a countably generated closure without repetitions

A countable signature of ternary operations suffices for all the
counterexample selectors of the kernel model. We use finite trees for
closure, then remove duplicate denotations. Retaining duplicates would
break extensionality after transporting application to `Nat`.
-/
namespace FormLang.Stage2.TermKernel.CountableHull

universe u

private def pair (m n : Nat) := (m+n) * (m+n) + m

private theorem pair_lt {m n a b : Nat} (h : m+n < a+b) : pair m n < pair a b := by
  have le := Nat.mul_le_mul h h
  rw [Nat.succ_mul, Nat.mul_succ] at le
  unfold pair
  omega

private theorem pair_inj {m n a b : Nat} (e : pair m n = pair a b) : m = a ∧ n = b := by
  have eq : m+n = a+b := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => Nat.ne_of_lt (pair_lt lt) e.symm)
    (Nat.le_of_not_gt fun lt => Nat.ne_of_lt (pair_lt lt) e)
  unfold pair at e
  rw [eq] at e
  omega

private inductive Tree where
  | seed (i : Nat)
  | node (i : Nat) (a b c : Tree)

private def Tree.code : Tree → Nat
  | .seed i => pair 0 i
  | .node i a b c => pair (i+1) (pair a.code (pair b.code c.code))

private theorem Tree.code_inj : Function.Injective Tree.code := by
  intro x y e
  induction x generalizing y with
  | seed i =>
    cases y with
    | seed => exact congrArg Tree.seed (pair_inj e).2
    | node => cases (pair_inj e).1
  | node i a b c ia ib ic =>
    cases y with
    | seed => cases (pair_inj e).1
    | node j u v w =>
      obtain ⟨ij, rest⟩ := pair_inj e
      obtain ⟨au, rest⟩ := pair_inj rest
      obtain ⟨bv, cw⟩ := pair_inj rest
      rw [Nat.succ.inj ij, ia au, ib bv, ic cw]

variable {D : Type u}

/-- Shift exactly the chains starting outside the range of `g`. -/
private inductive Shift (f : Nat → D) (g : D → Nat) : Nat → Prop where
  | start (n) : (¬ ∃ x, g x = n) → Shift f g n
  | step {n} : Shift f g n → Shift f g (g (f n))

private def Match (f : Nat → D) (g : D → Nat) (n : Nat) (x : D) :=
  (Shift f g n ∧ f n = x) ∨ (¬ Shift f g n ∧ g x = n)

private theorem enumerate (f : Nat → D) (g : D → Nat)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ d : Nat → D, Function.Injective d ∧ ∀ x, ∃ n, d n = x := by
  have total (n) : ∃ x, Match f g n x := by
    by_cases seen : ∃ x, g x = n
    · obtain ⟨x, hit⟩ := seen
      by_cases h : Shift f g n
      · exact ⟨_, .inl ⟨h,rfl⟩⟩
      · exact ⟨_, .inr ⟨h,hit⟩⟩
    · exact ⟨_, .inl ⟨.start _ seen,rfl⟩⟩
  let d (n) := Classical.choose (total n)
  have spec (n) : Match f g n (d n) := Classical.choose_spec (total n)
  refine ⟨d, ?_, ?_⟩
  · intro n m e
    rcases spec n with ⟨hn, an⟩ | ⟨hn, an⟩ <;> rcases spec m with ⟨hm, am⟩ | ⟨hm, am⟩
    · exact hf (an.trans (e.trans am.symm))
    · exact False.elim (hm ((congrArg g (an.trans e)).trans am ▸ hn.step))
    · exact False.elim (hn ((congrArg g (am.trans e.symm)).trans an ▸ hm.step))
    · exact an.symm.trans ((congrArg g e).trans am)
  · intro x
    by_cases h : Shift f g (g x)
    · have prev : ∀ {n}, Shift f g n → n = g x → ∃ k, Shift f g k ∧ f k = x := by
        rintro _ (⟨n,no⟩ | ⟨hn⟩) eq
        · exact False.elim (no ⟨x, eq.symm⟩)
        · exact ⟨_, hn, hg eq⟩
      obtain ⟨k,hk,eq⟩ := prev h rfl
      rcases spec k with ⟨_,hit⟩ | ⟨no,_⟩
      · exact ⟨k, hit.symm.trans eq⟩
      · exact False.elim (no hk)
    · rcases spec (g x) with ⟨bad,_⟩ | ⟨_,hit⟩
      · exact False.elim (h bad)
      · exact ⟨_, hg hit⟩

private def Tree.run (s : Nat → D) (F : Nat → D → D → D → D) : Tree → D
  | .seed i => s i
  | .node i a b c => F i (a.run s F) (b.run s F) (c.run s F)

/-- In particular, the carrier obtained here is literally `Nat`, not a
large-universe subtype and not a potentially nonextensional term syntax. -/
theorem closed (s : Nat → D) (hs : Function.Injective s) (F : Nat → D → D → D → D) :
    ∃ d : Nat → D, Function.Injective d ∧ (∀ i, ∃ n, d n = s i) ∧
      ∀ i a b c, ∃ n, d n = F i (d a) (d b) (d c) := by
  let E := {x : D // ∃ t, Tree.run s F t = x}
  let f (n) : E := ⟨s n, .seed n, rfl⟩
  let rep (x : E) := Classical.choose x.2
  have eq (x : E) : Tree.run s F (rep x) = x.1 := Classical.choose_spec x.2
  have inj : Function.Injective (fun x : E => (rep x).code) := by
    intro x y e
    exact Subtype.ext ((eq x).symm.trans ((congrArg (Tree.run s F) (Tree.code_inj e)).trans (eq y)))
  obtain ⟨d, hd, onto⟩ := enumerate f _ (fun _ _ e => hs (congrArg Subtype.val e)) inj
  refine ⟨fun n => (d n).1, fun _ _ e => hd (Subtype.ext e), ?_, ?_⟩
  · intro i
    obtain ⟨n, hit⟩ := onto (f i)
    exact ⟨n, congrArg Subtype.val hit⟩
  · intro i a b c
    let t := Tree.node i (rep (d a)) (rep (d b)) (rep (d c))
    obtain ⟨n, hit⟩ := onto ⟨_, t, rfl⟩
    refine ⟨n, (congrArg Subtype.val hit).trans ?_⟩
    change Tree.run s F t = _
    unfold t
    rw [Tree.run, eq, eq, eq]

end FormLang.Stage2.TermKernel.CountableHull
