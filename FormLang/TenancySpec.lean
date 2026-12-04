/-!
# Speculation: transient loads leave cache traces

Per-tenant (colored) caches, so the only remaining channel is speculation. A side-door
call `call i` is bounds checked (architecturally returns `mem i` only if the caller
owns `i`), but without a barrier the CPU transiently loads `mem i` and then the
caller-visible line `P + mem i` (Spectre v1 gadget) before the check resolves.

* `spec_leaks`: without a barrier, a tenant learns another tenant's stored value.
* `fence_ni`: with a speculation barrier, noninterference holds with timing included.
* `fence_price`: the barrier costs exactly one instruction per side-door call; loads
  and stores are unaffected.
-/

namespace FormLang.Tenancy.Spec

inductive Op | ld (a : Nat) | st (a v : Nat) | call (i : Nat)
deriving DecidableEq

structure S (Tn : Type) where
  mem : Nat → Nat
  c : Tn → Nat → Bool

variable {Tn : Type} [DecidableEq Tn] (own : Nat → Tn) (P : Nat)

def touch (s : S Tn) (u : Tn) (a : Nat) : S Tn :=
  ⟨s.mem, fun v b => if v = u ∧ b = a then true else s.c v b⟩

/-- One step: new state, result, cost (instructions + misses). -/
def step (fence : Bool) (u : Tn) : Op → S Tn → S Tn × Nat × Nat
  | .ld a, s => if own a = u then (touch s u a, s.mem a, if s.c u a then 1 else 2) else (s, 0, 1)
  | .st a v, s => if own a = u then
      (⟨fun b => if b = a then v else s.mem b, s.c⟩, 0, 1) else (s, 0, 1)
  | .call i, s => (if fence then s else touch s u (P + s.mem i),
      if own i = u then s.mem i else 0, if fence then 2 else 1)

def obs (fence : Bool) (u : Tn) : List (Tn × Op) → S Tn → List (Nat × Nat)
  | [], _ => []
  | (v, o) :: t, s => let r := step own P fence v o s
    (if v = u then [r.2] else []) ++ obs fence u t r.1

def purge (u : Tn) (t : List (Tn × Op)) : List (Tn × Op) := t.filter (fun p => p.1 = u)

def NI (fence : Bool) : Prop := ∀ u t s, obs own P fence u t s = obs own P fence u (purge u t) s

/-- **Spectre-style leak without a barrier.** Tenant `true` owns address 0 and stores
1; tenant `false` calls the side door on index 0 and then probes line 101. -/
theorem spec_leaks : ¬ NI (fun a => decide (a = 0)) 100 false := by
  intro h
  have := h false [(true, .st 0 1), (false, .call 0), (false, .ld 101)]
    ⟨fun _ => 0, fun _ _ => false⟩
  revert this; decide

/-- **The barrier restores noninterference** (timing included). -/
theorem fence_ni : NI own P true := by
  intro u t s
  have key : ∀ t (s s' : S Tn), (∀ a, own a = u → s.mem a = s'.mem a) → s.c u = s'.c u →
      obs own P true u t s = obs own P true u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _ _; rfl
    | cons p t ih =>
      intro s s' hm hc
      obtain ⟨v, o⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        cases o with
        | ld a =>
          by_cases ho : own a = v
          · refine List.cons_eq_cons.2 ⟨by simp [step, ho, hm a ho, hc], ih _ _ ?_ ?_⟩
            · simpa [step, ho, touch] using hm
            · funext b; simp [step, ho, touch, hc]
          · exact List.cons_eq_cons.2 ⟨by simp [step, ho], by simp only [step, ho, ↓reduceIte]; exact ih _ _ hm hc⟩
        | st a x =>
          by_cases ho : own a = v
          · refine List.cons_eq_cons.2 ⟨by simp [step, ho], ih _ _ ?_ ?_⟩
            · intro b hb; simp only [step, ho, ↓reduceIte]; split <;> simp [hm b hb]
            · simpa [step, ho] using hc
          · exact List.cons_eq_cons.2 ⟨by simp [step, ho], by simp only [step, ho, ↓reduceIte]; exact ih _ _ hm hc⟩
        | call i =>
          refine List.cons_eq_cons.2 ⟨?_, by simp only [step, ↓reduceIte]; exact ih _ _ hm hc⟩
          by_cases ho : own i = v <;> simp [step, ho, hm i]
      · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ ?_ ?_
        · cases o with
          | ld a => simp only [step]; split <;> simpa [touch] using hm
          | st a x =>
            intro b hb; simp only [step]; split
            · rename_i ho
              have : b ≠ a := fun e => hv (ho.symm.trans (e ▸ hb))
              simp [this, hm b hb]
            · exact hm b hb
          | call i => simpa [step] using hm
        · cases o with
          | ld a => simp only [step]; split <;> simp [touch, Ne.symm hv, hc]
          | st a x => simp only [step]; split <;> simp [hc]
          | call i => simpa [step] using hc
  exact key t s s (fun _ _ => rfl) rfl

/-- **Barrier price**: exactly one extra instruction per side-door call, nothing else. -/
theorem fence_price (u : Tn) (o : Op) (s : S Tn) :
    (step own P true u o s).2.2 = (step own P false u o s).2.2 + (match o with | .call _ => 1 | _ => 0) := by
  cases o <;> simp [step] <;> split <;> rfl

end FormLang.Tenancy.Spec
