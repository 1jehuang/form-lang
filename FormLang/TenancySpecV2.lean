/-!
# Spectre variants 2 (branch target injection) and 4 (speculative store bypass)

Companions to `TenancySpec`/`TenancySpecMit` (bounds-check bypass).

## Branch target buffer (`Btb`)
Every operation is an indirect branch by a tenant to a target. A mispredicted branch
costs `1`, a correctly predicted one `0`. Designs:
* `none`: one BTB shared by all tenants: `btb_leaks` (the co-runner's training is
  visible as a misprediction).
* `ibpb`: the BTB is cleared (indirect branch prediction barrier) on every kernel
  entry, extra cost `cI`: `ibpb_ni`, price `ibpb_cost` (`cI + 1` per branch).
* `retpoline`: indirect branches are never predicted, penalty `r`: `retp_ni`, price
  `r` per branch.
* `tagged`: BTB entries tagged per tenant (hardware): `tagged_ni`, price 0.
`btb_cheapest`: tagging is never worse than both software mitigations.

## Store bypass (`Ssb`)
A side-door call stores the caller's value into a kernel scratch buffer and loads it
back. Without mitigation the load can transiently read the stale value (the previous
caller's) and index the caller's probe lines with it.
* `ssb_leaks`: the stale value reaches the next caller's cache.
* `ssbd_ni`: speculative store bypass disable (stall `sd` per call) is NI.
* `perbuf_ni`: a per-tenant scratch buffer is NI with no stall (price 0, memory only).
-/

namespace FormLang.Tenancy.SpecV2

namespace Btb

inductive M | none | ibpb | retpoline | tagged
deriving DecidableEq

variable {Tn : Type} [DecidableEq Tn]

/-- BTB slots: `none` is the shared slot, `some u` is tenant `u`'s tagged slot. -/
abbrev S (Tn : Type) := Option Tn → Option Nat

def key (m : M) (u : Tn) : Option Tn := if m = .tagged then some u else none

def step (cI r : Nat) (m : M) (u : Tn) (t : Nat) (s : S Tn) : S Tn × Nat :=
  match m with
  | .retpoline => (s, r)
  | .ibpb => (fun k => if k = none then some t else none, cI + 1)
  | _ => (fun k => if k = key m u then some t else s k, if s (key m u) = some t then 0 else 1)

def obs (cI r : Nat) (m : M) (u : Tn) : List (Tn × Nat) → S Tn → List Nat
  | [], _ => []
  | (v, t) :: tr, s => let p := step cI r m v t s
    (if v = u then [p.2] else []) ++ obs cI r m u tr p.1

def purge (u : Tn) (t : List (Tn × Nat)) : List (Tn × Nat) := t.filter (fun p => p.1 = u)

def NI (cI r : Nat) (m : M) : Prop := ∀ u t s, obs (Tn := Tn) cI r m u t s = obs cI r m u (purge u t) s

theorem btb_leaks (cI r : Nat) : ¬ NI (Tn := Bool) cI r .none := by
  intro h
  have := h false [(false, 1), (true, 2), (false, 1)] (fun _ => none)
  revert this; simp [obs, purge, step, key]

/-- Generic transfer for a relation `R` on states. -/
theorem obs_rel (cI r : Nat) (m : M) (u : Tn) (R : S Tn → S Tn → Prop)
    (ho : ∀ v t s s', v ≠ u → R s s' → R (step cI r m v t s).1 s')
    (hs : ∀ t s s', R s s' → R (step cI r m u t s).1 (step cI r m u t s').1 ∧
      (step cI r m u t s).2 = (step cI r m u t s').2) :
    ∀ tr s s', R s s' → obs cI r m u tr s = obs cI r m u (purge u tr) s'
  | [], _, _, _ => rfl
  | (v, t) :: tr, s, s', h => by
    by_cases hv : v = u
    · subst hv
      obtain ⟨h1, h2⟩ := hs t s s' h
      simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte]
      rw [h2]; exact congrArg _ (obs_rel cI r m v R ho hs tr _ _ h1)
    · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
      exact obs_rel cI r m u R ho hs tr _ _ (ho v t s s' hv h)

theorem ibpb_ni (cI r : Nat) : NI (Tn := Tn) cI r .ibpb := fun u t s =>
  obs_rel cI r .ibpb u (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨trivial, rfl⟩) t s s trivial

theorem retp_ni (cI r : Nat) : NI (Tn := Tn) cI r .retpoline := fun u t s =>
  obs_rel cI r .retpoline u (fun _ _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ => ⟨trivial, rfl⟩) t s s trivial

theorem tagged_ni (cI r : Nat) : NI (Tn := Tn) cI r .tagged := fun u t s =>
  obs_rel cI r .tagged u (fun s s' => s (some u) = s' (some u))
    (fun v _ s s' hv h => by simp only [step, key, ↓reduceIte, Option.some.injEq]; rw [if_neg (Ne.symm hv)]; exact h)
    (fun t s s' h => by simp [step, key, h]) t s s rfl

/-- Prices per branch: IBPB `cI + 1`, retpoline `r`, tagged at most `1`. -/
theorem ibpb_cost (cI r : Nat) (u : Tn) (t : Nat) (s : S Tn) : (step cI r .ibpb u t s).2 = cI + 1 := rfl
theorem retp_cost (cI r : Nat) (u : Tn) (t : Nat) (s : S Tn) : (step cI r .retpoline u t s).2 = r := rfl
theorem tagged_cost_le (cI r : Nat) (u : Tn) (t : Nat) (s : S Tn) : (step cI r .tagged u t s).2 ≤ 1 := by
  simp only [step]; split <;> omega

/-- **Tagging is cheapest** whenever the retpoline penalty is at least one misprediction. -/
theorem btb_cheapest (cI r : Nat) (hr : 1 ≤ r) (u : Tn) (t : Nat) (s s' s'' : S Tn) :
    (step cI r .tagged u t s).2 ≤ (step cI r .ibpb u t s').2 ∧
    (step cI r .tagged u t s).2 ≤ (step cI r .retpoline u t s'').2 := by
  have := tagged_cost_le cI r u t s
  exact ⟨by rw [ibpb_cost]; omega, by rw [retp_cost]; omega⟩

end Btb

namespace Ssb

inductive M | none | ssbd | perbuf
deriving DecidableEq

variable {Tn : Type} [DecidableEq Tn]

/-- `buf k` is scratch buffer `k` (`none`: shared, `some u`: per tenant);
`pc u i`: tenant `u`'s probe line `i` is cached (colored, private to `u`). -/
structure S (Tn : Type) where
  buf : Option Tn → Nat
  pc : Tn → Nat → Bool

inductive Op | call (v : Nat) | probe (i : Nat)

def key (m : M) (u : Tn) : Option Tn := if m = .perbuf then some u else none

def tupd {α : Type} (f : Tn → α) (u : Tn) (x : α) : Tn → α := fun v => if v = u then x else f v

def step (sd : Nat) (m : M) (u : Tn) : Op → S Tn → S Tn × Nat
  | .call v, s =>
    let pc := if m = .ssbd then s.pc else tupd s.pc u (fun i => if i = s.buf (key m u) then true else s.pc u i)
    (⟨fun k => if k = key m u then v else s.buf k, pc⟩, if m = .ssbd then 1 + sd else 1)
  | .probe i, s => (⟨s.buf, tupd s.pc u (fun j => if j = i then true else s.pc u j)⟩, if s.pc u i then 0 else 1)

def obs (sd : Nat) (m : M) (u : Tn) : List (Tn × Op) → S Tn → List Nat
  | [], _ => []
  | (v, o) :: tr, s => let p := step sd m v o s
    (if v = u then [p.2] else []) ++ obs sd m u tr p.1

def purge (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) := t.filter (fun p => p.1 = u)

def NI (sd : Nat) (m : M) : Prop := ∀ u t s, obs (Tn := Tn) sd m u t s = obs sd m u (purge u t) s

theorem ssb_leaks (sd : Nat) : ¬ NI (Tn := Bool) sd .none := by
  intro h
  have := h false [(true, .call 5), (false, .call 0), (false, .probe 5)] ⟨fun _ => 0, fun _ _ => false⟩
  revert this; simp [obs, purge, step, key, tupd]

theorem obs_rel (sd : Nat) (m : M) (u : Tn) (R : S Tn → S Tn → Prop)
    (ho : ∀ v o s s', v ≠ u → R s s' → R (step sd m v o s).1 s')
    (hs : ∀ o s s', R s s' → R (step sd m u o s).1 (step sd m u o s').1 ∧
      (step sd m u o s).2 = (step sd m u o s').2) :
    ∀ tr s s', R s s' → obs sd m u tr s = obs sd m u (purge u tr) s'
  | [], _, _, _ => rfl
  | (v, o) :: tr, s, s', h => by
    by_cases hv : v = u
    · subst hv
      obtain ⟨h1, h2⟩ := hs o s s' h
      simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte]
      rw [h2]; exact congrArg _ (obs_rel sd m v R ho hs tr _ _ h1)
    · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
      exact obs_rel sd m u R ho hs tr _ _ (ho v o s s' hv h)

theorem ssbd_ni (sd : Nat) : NI (Tn := Tn) sd .ssbd := fun u t s =>
  obs_rel sd .ssbd u (fun s s' => s.pc u = s'.pc u)
    (fun v o s s' hv h => by
      cases o <;> simp only [step, ↓reduceIte, tupd, if_neg (Ne.symm hv)] <;> exact h)
    (fun o s s' h => by cases o <;> simp [step, h, tupd]) t s s rfl

theorem perbuf_ni (sd : Nat) : NI (Tn := Tn) sd .perbuf := fun u t s =>
  obs_rel sd .perbuf u (fun s s' => s.pc u = s'.pc u ∧ s.buf (some u) = s'.buf (some u))
    (fun v o s s' hv h => by
      cases o <;> simp only [step, key, ↓reduceIte, tupd, if_neg (Ne.symm hv), Option.some.injEq,
        reduceCtorEq] <;> exact h)
    (fun o s s' h => by cases o <;> simp [step, key, h.1, h.2, tupd]) t s s ⟨rfl, rfl⟩

/-- Prices per call: SSBD `1 + sd`, per-tenant buffer `1` (no stall). -/
theorem ssbd_cost (sd : Nat) (u : Tn) (v : Nat) (s : S Tn) : (step sd .ssbd u (.call v) s).2 = 1 + sd := rfl
theorem perbuf_cost (sd : Nat) (u : Tn) (v : Nat) (s : S Tn) : (step sd .perbuf u (.call v) s).2 = 1 := rfl

end Ssb

end FormLang.Tenancy.SpecV2
