/-!
# Two (or more) cores sharing a last-level cache

Each tenant runs on a core (`pin`); each core has a private one-line L1; all cores
share a direct-mapped LLC with `n` sets. Loads only; the observation is the result
and the cost (L1 miss, LLC miss).

* `shared_llc_leaks`: tenants on different cores, L1 flushed on every entry, still
  leak through the shared LLC (cross-core prime + probe). Per-core world-switch
  flushes cannot fix this: the other core never switches.
* `core_sharing_leaks`: with a colored LLC, two tenants time-sharing one core leak
  through its L1 unless it is flushed.
* `pinned_colored_ni`: core scheduling (distinct tenants on distinct cores) plus LLC
  coloring is noninterfering with timing included and needs no switch code: price 0.
* `gang_ni`: alternatively, flushing every cache (all L1s and the LLC) on entry is
  noninterfering; on a real machine this is only sound if no other tenant runs
  concurrently (gang scheduling), which the sequential trace models.
-/

namespace FormLang.Tenancy.Cores

structure C where
  instr : Nat
  l1miss : Nat
  llcmiss : Nat
deriving DecidableEq, Repr

structure S where
  mem : Nat → Nat
  l1 : Nat → Option Nat
  llc : Nat → Option Nat

def upd {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α := fun j => if j = i then v else f j

variable {Tn : Type} [DecidableEq Tn] (n : Nat) (own : Nat → Tn) (pin : Tn → Nat)

/-- `flushL1`: flush own core's L1 on entry; `flushAll`: flush every cache. -/
def step (flushL1 flushAll : Bool) (u : Tn) (a : Nat) (s : S) : S × Nat × C :=
  let s1 : S := if flushAll then ⟨s.mem, fun _ => none, fun _ => none⟩
    else if flushL1 then ⟨s.mem, upd s.l1 (pin u) none, s.llc⟩ else s
  if own a = u then
    (⟨s1.mem, upd s1.l1 (pin u) (some a), upd s1.llc (a % n) (some a)⟩, s1.mem a,
      ⟨1, if s1.l1 (pin u) = some a then 0 else 1,
        if s1.l1 (pin u) = some a ∨ s1.llc (a % n) = some a then 0 else 1⟩)
  else (s1, 0, ⟨1, 0, 0⟩)

def obs (f1 fa : Bool) (u : Tn) : List (Tn × Nat) → S → List (Nat × C)
  | [], _ => []
  | (v, a) :: t, s => let r := step n own pin f1 fa v a s
    (if v = u then [(r.2.1, r.2.2)] else []) ++ obs f1 fa u t r.1

def purge (u : Tn) (t : List (Tn × Nat)) : List (Tn × Nat) := t.filter (fun p => p.1 = u)

def NI (f1 fa : Bool) : Prop := ∀ u t s, obs n own pin f1 fa u t s = obs n own pin f1 fa u (purge u t) s

def s0 : S := ⟨fun _ => 0, fun _ => none, fun _ => none⟩

/-- **Cross-core leak through the LLC**: tenant `true` on core 0 owns 0, `false` on
core 1 owns 1, one LLC set, L1 flushed on every entry. -/
theorem shared_llc_leaks :
    ¬ NI 1 (fun a => decide (a = 0)) (fun u => if u then 0 else 1) true false := by
  intro h
  have := h false [(false, 1), (true, 0), (false, 1)] s0
  revert this; decide

/-- **Time-sharing a core leaks through its L1** even with a colored LLC (2 sets,
tenant `true` owns even addresses), without L1 flush. -/
theorem core_sharing_leaks :
    ¬ NI 2 (fun a => decide (a % 2 = 0)) (fun _ => 0) false false := by
  intro h
  have := h false [(false, 1), (true, 0), (false, 1)] s0
  revert this; decide

/-- **Core scheduling + LLC coloring: price 0.** -/
theorem pinned_colored_ni (col : Nat → Tn) (hcol : ∀ a, own a = col (a % n))
    (hpin : ∀ u v, pin u = pin v → u = v) : NI n own pin false false := by
  intro u t s
  let R : S → S → Prop := fun s s' => s.mem = s'.mem ∧ s.l1 (pin u) = s'.l1 (pin u) ∧
    ∀ i, col i = u → s.llc i = s'.llc i
  have key : ∀ t (s s' : S), R s s' → obs n own pin false false u t s =
      obs n own pin false false u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _; rfl
    | cons p t ih =>
      intro s s' ⟨hm, hl, hc⟩
      obtain ⟨v, a⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        by_cases ho : own a = v
        · have hca := hc (a % n) ((hcol a).symm.trans ho)
          refine List.cons_eq_cons.2 ⟨?_, ih _ _ ⟨?_, ?_, fun i hi => ?_⟩⟩
          · simp [step, ho, hm, hl, hca]
          · simp [step, ho, hm]
          · simp [step, ho, upd]
          · simp only [step, ho, ↓reduceIte, Bool.false_eq_true, upd]; split <;> simp_all
        · refine List.cons_eq_cons.2 ⟨?_, ih _ _ ⟨?_, ?_, ?_⟩⟩ <;> simp_all [step]
      · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        refine ih _ _ ⟨?_, ?_, fun i hi => ?_⟩
        · simp only [step]; split <;> simp [hm]
        · have hp : pin u ≠ pin v := fun e => hv (hpin _ _ e).symm
          simp only [step, Bool.false_eq_true, ↓reduceIte]; split <;> simp [upd, hp, hl]
        · simp only [step, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i ho
            have : i ≠ a % n := fun e => hv (ho.symm.trans ((hcol a).trans (e ▸ hi)))
            simp [upd, this, hc i hi]
          · exact hc i hi
  exact key t s s ⟨rfl, rfl, fun _ _ => rfl⟩

/-- **Gang flush**: flushing all caches on entry is noninterfering. -/
theorem gang_ni : NI n own pin false true := by
  intro u t s
  have key : ∀ t (s s' : S), s.mem = s'.mem → obs n own pin false true u t s =
      obs n own pin false true u (purge u t) s' := by
    intro t
    induction t with
    | nil => intro _ _ _; rfl
    | cons p t ih =>
      intro s s' hm
      obtain ⟨v, a⟩ := p
      by_cases hv : v = u
      · subst hv
        simp only [obs, purge, List.filter_cons, decide_true, ↓reduceIte, List.singleton_append]
        refine List.cons_eq_cons.2 ⟨?_, ih _ _ ?_⟩
        · simp only [step, ↓reduceIte]; split <;> simp [hm]
        · simp only [step, ↓reduceIte]; split <;> simp [hm]
      · simp only [obs, purge, List.filter_cons, hv, decide_false, ↓reduceIte, List.nil_append]
        exact ih _ _ (by simp only [step, ↓reduceIte]; split <;> simp [hm])
  exact key t s s rfl

end FormLang.Tenancy.Cores
