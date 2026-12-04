import FormLang.X86Ni
import FormLang.Tenancy

/-!
# Shared second-level TLB with set associativity and LRU

Real x86 parts have a unified second-level TLB (STLB) shared by all PCIDs: set
associative, with (pseudo-)LRU replacement. A tag includes the PCID, so a tenant never
*hits* another's entries, but entries compete for ways.

* `lru W l x`: one LRU access to a set holding the list `l` (most recent first, at most
  `W` ways); returns the new set and whether it hit.
* `DSh`: the shared STLB (`NS` sets, `W` ways, tags `(tenant, vpn)`). `stlb_leaks`:
  it is **not** noninterfering, timing included: another tenant's two accesses evict
  `u`'s entry and turn `u`'s hit into a miss (a page walk).
* `DPart`: the fix, way partitioning: in every set tenant `u` owns `w u` ways and LRU
  runs within its ways. `part_ni`: noninterfering with timing included.
  `part_cost_complete`: identical observations (price `0`) to a dedicated STLB with
  `w u` ways per set for each tenant.
* `lru_hit_again`, `lru_len`: LRU sanity (a repeated access hits when `W ≥ 1`; a set
  never exceeds `W` ways).

Cost of a miss: one page walk (`walk`), on top of the instruction.
-/

namespace FormLang.X86.Stlb
open FormLang FormLang.Tenancy FormLang.X86 FormLang.X86.Ni

/-- One LRU access. -/
def lru {α : Type} [DecidableEq α] (W : Nat) (l : List α) (x : α) : List α × Bool :=
  if x ∈ l then (x :: l.erase x, true) else ((x :: l).take W, false)

theorem lru_hit_again {α : Type} [DecidableEq α] (W : Nat) (hW : 1 ≤ W) (l : List α) (x : α) :
    (lru W (lru W l x).1 x).2 = true := by
  unfold lru
  split
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
    simp

theorem lru_len {α : Type} [DecidableEq α] (W : Nat) (l : List α) (hl : l.length ≤ W) (x : α) :
    (lru W l x).1.length ≤ W := by
  unfold lru
  split
  · rename_i h
    have := List.length_erase_of_mem h
    simp only [List.length_cons]
    have : 0 < l.length := List.length_pos_of_mem h
    omega
  · simp; omega

def ev (hit : Bool) : Nat × Cost Res :=
  (if hit then 1 else 0, cv 1 0 0 0 0 (if hit then 0 else 1) 0 0)

variable {Tn : Type} [DecidableEq Tn]

/-- The shared STLB: `NS` sets of `W` ways, tags `(tenant, vpn)`. -/
abbrev DSh (NS W : Nat) : Design Res Tn where
  Op := Tn × Nat
  St := Nat → List (Tn × Nat)
  owner o := o.1
  step o s := let r := lru W (s (o.2 % NS)) o
    (fun j => if j = o.2 % NS then r.1 else s j, ev r.2)

/-- **The shared STLB leaks** (timing included): with one set of two ways, tenant
`false` touching two pages evicts tenant `true`'s entry. -/
theorem stlb_leaks : ¬ NI .included (DSh (Tn := Bool) 1 2) (fun _ => []) := by
  intro h
  have := congrArg (List.map Prod.fst)
    (h true [(true, 0), (false, 1), (false, 2), (true, 0)])
  revert this
  simp only [map_mask_incl]
  decide

/-- Way partitioning: tenant `u` owns `w u` ways of every set. -/
abbrev DPart (NS : Nat) (w : Tn → Nat) : Design Res Tn where
  Op := Tn × Nat
  St := Tn → Nat → List Nat
  owner o := o.1
  step o s := let r := lru (w o.1) (s o.1 (o.2 % NS)) o.2
    (fun v j => if v = o.1 ∧ j = o.2 % NS then r.1 else s v j, ev r.2)

theorem part_gen (NS : Nat) (w : Tn → Nat) (u : Tn) :
    ∀ (t : List (Tn × Nat)) (s1 s2 : Tn → Nat → List Nat), s1 u = s2 u →
      view u ((DPart NS w).run t s1) = view u ((DPart NS w).run ((DPart NS w).purge u t) s2)
  | [], _, _, _ => rfl
  | o :: t, s1, s2, h => by
    by_cases hv : o.1 = u
    · have hp : (DPart NS w).purge u (o :: t) = o :: (DPart NS w).purge u t := by
        simp [Design.purge, List.filter_cons, hv]
      rw [hp]
      show view u ((o.1, _) :: _) = view u ((o.1, _) :: _)
      rw [view_cons, view_cons]
      simp only [hv, if_true]
      have e : s1 o.1 = s2 o.1 := hv ▸ h
      congr 1
      · rw [h]
      · apply part_gen NS w u t
        funext j
        rw [← hv] at h ⊢
        simp only [true_and, h]
    · have hp : (DPart NS w).purge u (o :: t) = (DPart NS w).purge u t := by
        simp [Design.purge, List.filter_cons, hv]
      rw [hp]
      show view u ((o.1, _) :: _) = _
      rw [view_cons]
      simp only [hv, if_false]
      apply part_gen NS w u t
      funext j
      simp only [DPart, Ne.symm hv, false_and, if_false]
      exact congrFun h j

/-- **Way-partitioned STLB is noninterfering**, timing included. -/
theorem part_ni (NS : Nat) (w : Tn → Nat) (s : Tn → Nat → List Nat) :
    NI .included (DPart NS w) s := by
  intro u t
  rw [map_mask_incl, map_mask_incl]
  exact part_gen NS w u t s s rfl

/-- The reference: each tenant has a dedicated STLB of `w u` ways per set. -/
abbrev DDed (NS : Nat) (w : Tn → Nat) : Design Res Tn where
  Op := Tn × Nat
  St := Tn → Nat → List Nat
  owner o := o.1
  step o σ := let r := lru (w o.1) (σ o.1 (o.2 % NS)) o.2
    (fun v => if v = o.1 then (fun j => if j = o.2 % NS then r.1 else σ v j) else σ v, ev r.2)

theorem part_run (NS : Nat) (w : Tn → Nat) :
    ∀ (t : List (Tn × Nat)) (s : Tn → Nat → List Nat),
      (DPart NS w).run t s = (DDed NS w).run t s
  | [], _ => rfl
  | o :: t, s => by
    have e : (DPart NS w).step o s = (DDed NS w).step o s := by
      simp only [DPart, DDed, Prod.mk.injEq, and_true]
      funext v j
      by_cases hv : v = o.1 <;> simp [hv]
    show (o.1, ((DPart NS w).step o s).2) :: (DPart NS w).run t ((DPart NS w).step o s).1 =
      (o.1, ((DDed NS w).step o s).2) :: (DDed NS w).run t ((DDed NS w).step o s).1
    rw [e, part_run NS w t]

theorem lrel_refl : ∀ l : List (Nat × Cost Res),
    LRel (fun a b => a.1 = b.1 ∧ a.2 ≤ b.2 + 0) l l
  | [] => .nil
  | x :: l => .cons ⟨rfl, fun r => by simp [Cost.add_get]⟩ (lrel_refl l)

/-- **Cost-complete at price `0`** against the dedicated per-tenant STLBs. -/
theorem part_cost_complete (NS : Nat) (w : Tn → Nat) (s : Tn → Nat → List Nat) :
    CostComplete (DPart NS w) (DDed NS w) s s := by
  refine ⟨id, fun _ => rfl, fun u t => ?_⟩
  rw [List.map_id, part_run]
  exact lrel_refl _

end FormLang.X86.Stlb
