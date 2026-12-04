import FormLang.TenancySetMin

/-!
# Mixed-strategy minimality in the set model (PCID-tagged TLB)

TLB counterpart of `cache_reset_per_set`. TLB entries are tagged with the tenant
(PCID), and the switch code runs under the incoming tenant's tag. `tlb_reset_per_set`:
in every noninterfering switch, for every TLB set shared by two tenants, the switch
contains a TLB flush or an access to that set (which retags the set to the incoming
tenant). `tlb_price_lower` is the cost form. So the eviction design of
`TenancySetMin` cannot drop its TLB flush unless it also touches every shared TLB set.

Proof idea: entries tagged with the victim's PCID only ever come from the victim's own
accesses (`dom_other`), so the attacker's misses with another tenant interleaved are
pointwise at least its misses without (`dom_run`), and strictly more on the shared set.
-/

namespace FormLang.Tenancy.SetHw

variable {Tn : Type} [DecidableEq Tn] (n : Nat)

/-- Every `B`-tagged entry of `s1` is also in `s2`. -/
def Dom (B : Tn) (s1 s2 : S Tn) : Prop := ∀ j a, s1.tlb j = some (B, a) → s2.tlb j = some (B, a)

theorem dom_trans (B : Tn) {s1 s2 s3 : S Tn} (h1 : Dom B s1 s2) (h2 : Dom B s2 s3) : Dom B s1 s3 :=
  fun j a h => h2 j a (h1 j a h)

/-- Code run under another tag adds no `B`-tagged entries. -/
theorem dom_other (A B : Tn) (hAB : A ≠ B) : ∀ (is : List I) (s : S Tn), Dom B (exL n A is s).1 s
  | [], _ => fun _ _ h => h
  | i :: is, s => by
    refine dom_trans B (dom_other A B hAB is (ex1 n A i s).1) ?_
    intro j a h
    cases i with
    | ld b => simp only [ex1, upd] at h; split at h <;> simp_all
    | st b v => simp only [ex1, upd] at h; split at h <;> simp_all
    | fc => exact h
    | ft => simp [ex1] at h
    | nop => exact h

/-- Running the same code under `B` from a dominated state misses at least as often. -/
theorem dom_run (B : Tn) : ∀ (is : List I) (s1 s2 : S Tn), Dom B s1 s2 →
    Dom B (exL n B is s1).1 (exL n B is s2).1 ∧ (exL n B is s2).2.tmiss ≤ (exL n B is s1).2.tmiss
  | [], _, _, h => ⟨h, Nat.le_refl _⟩
  | i :: is, s1, s2, h => by
    have h1 : Dom B (ex1 n B i s1).1 (ex1 n B i s2).1 ∧ (ex1 n B i s2).2.tmiss ≤ (ex1 n B i s1).2.tmiss := by
      cases i with
      | ld a =>
        refine ⟨fun j b hj => ?_, ?_⟩
        · simp only [ex1, upd] at hj ⊢; split at hj
          · rename_i hja; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hj
            simp [hja, hj]
          · rename_i hne; simp only [hne, ↓reduceIte]; exact h j b hj
        · simp only [ex1, acc]; by_cases e : s1.tlb (a % n) = some (B, a)
          · simp [e, h _ _ e]
          · simp only [e, ↓reduceIte]; split <;> omega
      | st a v =>
        refine ⟨fun j b hj => ?_, ?_⟩
        · simp only [ex1, upd] at hj ⊢; split at hj
          · rename_i hja; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hj
            simp [hja, hj]
          · rename_i hne; simp only [hne, ↓reduceIte]; exact h j b hj
        · simp only [ex1, acc]; by_cases e : s1.tlb (a % n) = some (B, a)
          · simp [e, h _ _ e]
          · simp only [e, ↓reduceIte]; split <;> omega
      | fc => exact ⟨h, Nat.le_refl _⟩
      | ft => exact ⟨fun _ _ hj => by simp [ex1] at hj, Nat.le_refl _⟩
      | nop => exact ⟨h, Nat.le_refl _⟩
    obtain ⟨d, k⟩ := dom_run B is _ _ h1.1
    simp only [exL, add_tmiss]
    exact ⟨d, Nat.add_le_add h1.2 k⟩

/-- Code with no TLB flush and no access to set `i` leaves TLB set `i` alone. -/
theorem tlb_avoid (u : Tn) (i : Nat) : ∀ (is : List I) (s : S Tn), .ft ∉ is →
    (∀ z ∈ is, ¬ InSet n i z) → (exL n u is s).1.tlb i = s.tlb i
  | [], _, _, _ => rfl
  | z :: zs, s, hf, hi => by
    have hf' : .ft ∉ zs := fun e => hf (List.mem_cons_of_mem _ e)
    have hz := hi z List.mem_cons_self
    simp only [exL]
    rw [tlb_avoid u i zs _ hf' (fun w hw => hi w (List.mem_cons_of_mem _ hw))]
    cases z with
    | ld a => simp only [InSet] at hz; simp [ex1, upd, Ne.symm hz]
    | st a v => simp only [InSet] at hz; simp [ex1, upd, Ne.symm hz]
    | fc => rfl
    | ft => exact absurd List.mem_cons_self hf
    | nop => rfl

variable (own : Nat → Tn)

/-- **Per shared TLB set, flush or retag.** -/
theorem tlb_reset_per_set (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn) :
    .ft ∈ pre ∨ ∃ z ∈ pre, InSet n (y % n) z := by
  refine Classical.byContradiction fun hn => ?_
  have hf : .ft ∉ pre := fun h => hn (Or.inl h)
  have hi : ∀ z ∈ pre, ¬ InSet n (y % n) z := fun z hz h => hn (Or.inr ⟨z, hz, h⟩)
  have e := congrArg C.tmiss (two_traces n own pre hni A B hAB x y hx hy s)
  rw [exL_append, exL_append] at e
  simp only [add_tmiss] at e
  generalize hq : (step n own pre B (.ld y) s).1 = q at e
  have hA : (step n own pre A (.ld x) q).1 = (ex1 n A (.ld x) (exL n A pre q).1).1 := by
    simp [step, Op.addr, hx, Op.raw]
  rw [hA] at e
  generalize hr : (ex1 n A (.ld x) (exL n A pre q).1).1 = r at e
  have hd : Dom B r q := by
    rw [← hr]
    exact dom_trans B (dom_other n A B hAB [.ld x] _) (dom_other n A B hAB pre q)
  obtain ⟨-, k⟩ := dom_run n B pre r q hd
  have t1 : (exL n B pre r).1.tlb (y % n) = some (A, x) := by
    rw [tlb_avoid n B _ pre r hf hi, ← hr]; simp [ex1, upd, hset]
  have t2 : (exL n B pre q).1.tlb (y % n) = some (B, y) := by
    rw [tlb_avoid n B _ pre q hf hi, ← hq]; exact (after_ld n own pre B y s hy).2
  have m1 : (exL n B [.ld y] (exL n B pre r).1).2.tmiss = 1 := by
    simp [exL, ex1, acc, t1, hAB]; rfl
  have m2 : (exL n B [.ld y] (exL n B pre q).1).2.tmiss = 0 := by
    simp [exL, ex1, acc, t2]; rfl
  rw [m1, m2] at e
  omega

/-- **TLB price lower bound**: a TLB flush or a retagging access to the shared set. -/
theorem tlb_price_lower (pre : List I) (hni : NI n own pre) (A B : Tn) (hAB : A ≠ B)
    (x y : Nat) (hx : own x = A) (hy : own y = B) (hset : x % n = y % n) (s : S Tn) :
    (.ft ∈ pre ∧ 1 ≤ (exL n B pre s).2.flush) ∨ (∃ z ∈ pre, InSet n (y % n) z) := by
  rcases tlb_reset_per_set n own pre hni A B hAB x y hx hy hset s with h | h
  · left; refine ⟨h, ?_⟩
    clear hni
    induction pre generalizing s with
    | nil => simp at h
    | cons z zs ih =>
      simp only [exL, add_flush]
      rcases List.mem_cons.1 h with rfl | h'
      · simp [ex1]
      · have := ih (ex1 n B z s).1 h'; omega
  · exact Or.inr h

end FormLang.Tenancy.SetHw
